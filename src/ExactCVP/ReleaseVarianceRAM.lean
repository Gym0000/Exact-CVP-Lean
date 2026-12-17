import ExactCVP.ReleaseLevelFields
import ExactCVP.ReleaseSetup
import ExactCVP.ReleaseReverseRAM
import RSA.RAM.Lib.Scalar.Normalize
import ExactCVP.ReleaseVarianceRAMBudget
import ExactCVP.ReleaseVarianceRAMCombined
import ExactCVP.ReleaseVarianceRAMBoundary
import ExactCVP.ReleaseVarianceRAMFull
import ExactCVP.ReleaseVarianceRAMShear

/-!
# Physical prefix variances and the common reverse-sampling reservation

The fixed 110-instruction text consumes a six-word descriptor at 200
(d base, e base, shear diagonal base, D, Q.num, Q.den) and the caller's
cut, destination and precision in 251, 252 and 255. It initializes its
own scratch and runs the physical normalizer once per index. After the
two stores, two halving loops measure the canonical magnitudes. The result
is the maximum in 212, the stride in 254 and the total reservation in 213.

* `cache_run` takes any cache. `release` uses the three concrete arrays
  for a prepared basis and proves the reader identity. `runs` allows any
  larger window and an upper bound on the input field width.
* `placed_release` gives the actual ordered stores and all-prefix resource
  and frame guarantees, at any host address. `polynomial` expands the
  meters. Only the bit lengths of addresses affect the price of placement.
* `handoff` supplies the reverse sampler's entire input when its other data
  are resident. `combined_run` executes the two texts back to back.
* `empty_exact`, `zero_sample`, `sample_dirty`, `shear_run` and `full_cut` test boundary
  behavior. In particular no cell of the destination is assumed fresh.
-/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open CVP.BinaryFiber RationalChart LevelReuse
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open IntegerReverse (tapeBits)

variable {d r D J k p : ℕ} {m : Memory} {a : Bases}
    {B : Spec.Basis D (15*d+r)} {M : Maps (15*d) r} {t : Fin D → ℚ}
    {hk : k ≤ 15*d+r} {Q : ℚ}

/-- The multiplication order of the physical products implements the
squared factors in the rational variance formula. -/
theorem formula (C : Cache (15*d+r)) (M : Maps (15*d) r) (J : ℕ)
    (hk : k ≤ 15*d+r) (Q : ℚ) (i : Fin k) :
    let l := i.castLE hk
    let delta := Shear.T M J l l
    widths C M J hk Q i =
      ((Q.num * C.before l * C.denominator^2 : ℤ) : ℚ) /
      (((Q.den : ℤ) * delta^2 * C.entries l l : ℤ) : ℚ) := by
  intro l delta
  rw [← fields_q, Data.q_eq]
  simp only [Data.num, Data.den, fields, l, delta, pow_two, mul_assoc]

/-- The word-level entry point. All arrays are ordinary contiguous signed
words. Only the result region has to be separate from the three sources.
The output works for every binary map of the same shape. -/
theorem release (full : LinearIndependent ℚ B.col) (sep : Separate a k)
    (desc : WordsAt m 200 [a.d, a.e, a.delta, (prepare B t).denominator, Q.num, Q.den])
    (cut : m 251 = (k : ℤ)) (dst : m 252 = (a.qs : ℤ)) (prec : m 255 = (p : ℤ))
    (ds : WordsAt m a.d (vw fun i : Fin k => (prepare B t).before (i.castLE hk)))
    (es : WordsAt m a.e (vw fun i : Fin k =>
      (prepare B t).entries (i.castLE hk) (i.castLE hk)))
    (shear : WordsAt m a.delta (vw fun i : Fin k =>
      Shear.T M J (i.castLE hk) (i.castLE hk))) :
    let x := fields (prepare B t) M J hk Q
    let w := RationalReader.width B hk J Q
    let H := x.fieldBits
    Runs (window a k H p) text m (ticks k H) (writes a.qs k) (fun u =>
      (∀ N : Maps (15*d) r, Prepared (levelWidthSq B N J hk Q) a.qs w p u) ∧
      u 212 = (w : ℤ) ∧ u 254 = (tapeBound w p : ℤ) ∧ u 213 = (tapeBits k w p : ℤ) ∧
      w ≤ 4*H+1 ∧ Input x a p u ∧
      ∀ b : ReverseRAM.Bases, a.qs = b.qs → Controls b (15*d+r) m →
        WordsAt u 248 (ReverseRAM.header b (15*d+r) k w p)) := by
  intro x w H
  have h : Input x a p m := input_iff.mpr ⟨desc, cut, dst, prec, ds, es, shear⟩
  apply (intrinsic_run sep h).result
  intro u frame out
  have fixed := out.prepared full
  refine ⟨?_, fixed.peak, fixed.stride, fixed.total,
    (prepared_peak M J hk Q t full).ge.trans out.prog.small, out.input, ?_⟩
  · intro N
    have eq : levelWidthSq B N J hk Q = levelWidthSq B M J hk Q := by
      rw [← prepared_q N J hk Q t full, ← prepared_q M J hk Q t full,
        fields_independent _ N M]
    rw [eq]
    exact fixed
  · intro b eq controls
    rw [eq] at fixed
    exact fixed.header (controls.frame sep frame)

/-- One physical run in an arbitrary live caller, through the last instruction
of the reservation code. The ordered stores, frame, prices and continuation
all use that same fuel. The word bound applies to changes, allowing arbitrary
pre-existing data even in cells that will later be overwritten. -/
theorem placed_release {P : Program} {s : State}
    (full : LinearIndependent ℚ B.col) (sep : Separate a k)
    (h : Input (fields (prepare B t) M J hk Q) a p s.mem) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc)) :
    let n := 15*d+r
    let x := fields (prepare B t) M J hk Q
    let w := RationalReader.width B hk J Q
    let H := x.fieldBits
    let W := window a k H p
    let A := baseBits a s.pc
    ∃ z fuel, Execution W (s.pc+110) P s z x a H p fuel ∧
      run P fuel s = PMF.pure z ∧ z.pc = s.pc+110 ∧ z.halted = false ∧
      Prepared (levelWidthSq B M J hk Q) a.qs w p z.mem ∧ w ≤ 4*H+1 ∧
      Schedule P (s.pc+48) s x a 0 fuel ∧
      fuel ≤ 18+n*(104*H+97) ∧ z.time ≤ s.time + timeBudget A n H p ∧
      z.peak ≤ max s.peak (space s.mem + spaceBudget A n H p) ∧
      PrefixIn text s.mem fuel (writes a.qs k) ∧
      WritePrefix P s fuel (writes a.qs k) ∧
      LinftySVP.Algorithm.LinkedBounds.PrefixBounds P s fuel W.hi (W.env 110).width ∧
      (∀ j ≤ fuel, ∀ v ∈ (run P j s).support,
        SameOutside (writes a.qs k) s.mem v.mem ∧ Input x a p v.mem ∧
        ∀ i, v.mem i = s.mem i ∨ bits (v.mem i) ≤ 2*wordBudget A n H p+1) ∧
      ∀ extra, run P (fuel+extra) s = run P extra z := by
  intro n x w H W A
  have l := tight sep H p
  obtain ⟨z, fuel, all⟩ := placed l h le_rfl live
  have e := all P code _ le_rfl
  obtain ⟨count, time, peak⟩ := e.budget hk
  refine ⟨z, fuel, e, e.span.run, e.pc, e.live, e.result.prepared full,
    (prepared_peak M J hk Q t full).ge.trans e.result.prog.small,
    e.schedule l le_rfl live code, count.trans_eq (ticks_eq ..), time, peak,
    e.pre, e.stores, e.data.bounds, ?_, e.continue_run⟩
  intro j hj v hv
  obtain ⟨frame, input, _⟩ := e.preserved sep j hj v hv
  refine ⟨frame, input, fun i => ?_⟩
  exact ((e.resources l j hj v hv).1 i).imp_right fun small =>
    small.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (word_le hk a s.pc H p)) _)

/-- In the consecutive layout, even transient data widths are polynomial
in the three input parameters alone. Relocation can still affect bit time. -/
theorem packed_word {n H : ℕ} (hk : k ≤ n) (p : ℕ) :
    ((window (packed 258 k) k H p).env 110).width ≤ 4*H+6*p+6*n+103 := by
  have top : max (window (packed 258 k) k H p).hi 110 ≤ 258+5*k := by
    simp only [window, packed]
    omega
  have addr := (Nat.size_le_size top).trans (ScalarBounds.size_add
    (show Nat.size 258 ≤ 5*k+9 from (show Nat.size 258 ≤ 9 by decide).trans (by omega))
    ((Setup.size_self _).trans (Nat.le_add_right ..)))
  change width k H p + (max (window (packed 258 k) k H p).hi 110).size + 2 ≤ _
  rw [width_eq]
  omega

theorem Execution.packed_bounds {P : Program} {s z : State} {n H fuel L : ℕ}
    {x : Data k} (e : Execution (window (packed 258 k) k H p) L P s z x (packed 258 k) H p fuel)
    (hk : k ≤ n) :
    fuel ≤ 18+n*(104*H+97) ∧
    ∀ j ≤ fuel, ∀ v ∈ (run P j s).support, ∀ i,
      v.mem i = s.mem i ∨ bits (v.mem i) ≤ 8*H+12*p+12*n+207 := by
  refine ⟨(e.count.trans (ticks_le hk H)).trans_eq (ticks_eq ..), ?_⟩
  intro j hj v hv i
  have l := tight (packed_separate (by decide : 256 < 258) k) H p
  have bound := packed_word (H := H) hk p
  exact ((e.resources l j hj v hv).1 i).imp_right fun small => small.trans (by omega)

-- Executable code, encodings and meters.
#print axioms text
#print axioms combined
#print axioms Data.num
#print axioms Data.den
#print axioms Data.q
#print axioms Data.fieldBits
#print axioms Data.peak
#print axioms fields
#print axioms descriptor
#print axioms window
#print axioms width
#print axioms ticks
#print axioms timeBudget
#print axioms spaceBudget

-- Arithmetic, branches, loop, placement and handoff.
#print axioms formula
#print axioms prepared_q
#print axioms prepared_peak
#print axioms fields_independent
#print axioms RSA.RAM.Lib.Scalar.normCore_run
#print axioms Setup.size_run
#print axioms reduce_run
#print axioms measure_run
#print axioms reserve_run
#print axioms one_step
#print axioms scan_run
#print axioms runs
#print axioms cache_run
#print axioms release
#print axioms packed_input
#print axioms handoff
#print axioms combined_run
#print axioms polynomial
#print axioms placed
#print axioms Execution.schedule
#print axioms placed_release
#print axioms Execution.packed_bounds

-- Dirty and boundary runs.
#print axioms empty_exact
#print axioms zero_sample
#print axioms sample_dirty
#print axioms shear_run
#print axioms full_cut

end CVPRelease.VarianceRAM
