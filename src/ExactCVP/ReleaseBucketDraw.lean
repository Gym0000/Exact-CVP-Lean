import ExactCVP.ReleaseTapeRAM
import ExactCVP.ReleaseTruncateBits
import ExactCVP.ReleaseBucketOrder
import ExactCVP.ReleaseBucketDrawContinuation
import ExactCVP.ReleaseBucketDrawBoundary
import ExactCVP.ReleaseBucketDrawPass

/-!
# Dense bucket draw on the sparse RAM

* `code` is fixed returning text. Its physical image `program pc` occupies
  50 instructions. Only the five words in `Entry` are supplied by the caller.
* `front_end` gives the physical segment, exact law of the two fields,
  paid prefix bounds and per-exit memory facts. `draw_segment` additionally
  presents a return function indexed by the mathematical draw.
* `physical_run` retains the setup, actual TapeRAM call and suffix as
  separate certificates. `setup_runs` and `finish_runs` are the deterministic
  library judgements. `draw_after` composes with an arbitrary earlier segment.
* `single_pass` and `partial_tape` identify each high write and the exact
  tape contents at every supported prefix.
* `zero_bits`, `rank_zero`, `k_pow`, `k_before`, `layout_test`, `order_test`
  and `placement_test` check the boundary cases and a concrete relocated run.

The writer starts at p with the row-major matrix and then the common offset.
The final pointer in 206 is the offset address. Register 208 is the first
untouched future row cell. The code never reads the signed table or fills
any of the future arrays.
-/

namespace CVPRelease.BucketDraw

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TapeRAM

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds

variable {P : LinftySVP.Algorithm.Program} {s : LinftySVP.Algorithm.State} {u n Q b p : ℕ}

/-- Full interface at any physical placement. Every observed exit includes
its exact transition count, the caller's charged state and the draw read
from the two physical pointers. The prefix bound includes both endpoints. -/
theorem front_end (pos : 0 < u) (high : 257 < p) (e : Entry s.mem u n Q b p)
    (live : s.halted = false) (placed : At P s.pc (image code s.pc)) :
    PrefixIn code s.mem (ticks u n) (writes u n p) ∧
    PrefixBounds P s (ticks u n) (p + len u n) (2*width u n Q p P.length + 2) ∧
    PrefixSafe P s (ticks u n) (cost u n Q p P.length) (writes u n p) ∧
    CoinSchedule P s (ticks u n) (setupTicks u + 6) (len u n) ∧
    StorePlan P s (ticks u n) (setupTicks u + 8) p (len u n) ∧
    Flow.Segment P s (ticks u n) (observed P s u n) ∧
    (observed P s u n).map Flow.Exit.value = Truncate.uniform (Sample u n) ∧
    (run P (ticks u n) s).map (Draw.observe p (len u n)) = Draw.fairBits (len u n) ∧
    (run P (ticks u n) s).map (read u n p) = Truncate.uniform (Sample u n) ∧
    (run P (ticks u n) s).map (readDesc u n) = Truncate.uniform (Sample u n) ∧
    (∀ x ∈ (observed P s u n).support,
      x.ticks = ticks u n ∧ Returned s u n Q b p x.value x.state) ∧
    ∀ i ≤ ticks u n, ∀ y ∈ (run P i s).support, Entry y.mem u n Q b p ∧
      ∀ a, 256 < a → (a < p ∨ xp u n p ≤ a) → y.mem a = s.mem a := by
  obtain ⟨_, _, path⟩ := physical_run (w := win u n Q p high) ⟨high, le_rfl, le_rfl⟩
    pos e live placed
  refine ⟨prefixIn high pos e, prefix_bounds path pos, paid path pos,
    coin_schedule high pos e live placed, single_pass high pos e live placed,
    ?_, ?_, path.tape_marginal, path.marginal,
    path.descriptor_marginal, ?_, ?_⟩
  · rw [path.observed_eq]
    exact path.sample_call.segment
  · rw [path.observed_eq, exits_value]
  · intro x hx
    rw [path.observed_eq, exits] at hx
    obtain ⟨φ, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    exact ⟨rfl, path.returned high e φ⟩
  · intro i hi y hy
    obtain ⟨inputs, frame, _⟩ := preserve_prefix path high e hi hy
    exact ⟨inputs, frame⟩

/-- Raw-word caller interface, with the logarithm, quota and offsets
expanded in the final pilot predicate. -/
theorem descriptor_return (pos : 0 < u) (high : 258 ≤ p)
    (count : s.mem 100 = (u : ℤ)) (rank : s.mem 101 = (n : ℤ))
    (quota : s.mem 102 = (Q : ℤ)) (base : s.mem 103 = (b : ℤ)) (free : s.mem 104 = (p : ℤ))
    (live : s.halted = false) (placed : At P s.pc (program s.pc))
    {y : LinftySVP.Algorithm.State} (hy : y ∈ (run P (ticks u n) s).support) :
    let K := Nat.log 2 u
    let E := p + K*n
    let X := E + K
    let L := X + u*n
    let R := L + u
    let H := R + u
    let J := H + 2^K + 2^K + u
    let O := J + 2^K + 2^K + u + 1
    Pilot.B.desc y.mem u n K Q E p X L R H J O ∧
    Entry y.mem u n Q b p ∧
    (∀ a, 256 < a → (a < p ∨ X ≤ a) → y.mem a = s.mem a) ∧
    (∀ xs : List (Spec.Coeff n), ∀ q : List Bool,
      let I := BucketOrder.input (readDesc u n y) xs q
      Pilot.B.Tagged y.mem p (Pilot.B.flat I.a) ∧ Pilot.B.Tagged y.mem E (List.ofFn I.e)) := by
  have result := support_return (u := u) (n := n) (Q := Q) (b := b) (p := p)
    high pos ⟨count, rank, quota, base, free⟩ live placed hy
  exact ⟨result.desc, result.inputs, result.high, result.pilot⟩

/-- Every partial tape extends to a physical return. Earlier locations
already contain exactly their final tags, and later locations retain their
old signed values until the step which stores each tag. -/
theorem partial_tape (pos : 0 < u) (high : 257 < p) (e : Entry s.mem u n Q b p)
    (live : s.halted = false) (placed : At P s.pc (image code s.pc))
    {i : ℕ} (hi : i ≤ ticks u n) {y : LinftySVP.Algorithm.State} (hy : y ∈ (run P i s).support) :
    ∃ φ : Sample u n, ∃ z ∈ (run P (ticks u n - i) y).support,
      Returned s u n Q b p φ z ∧
      ∀ t : Fin (len u n), y.mem (p+t.val) =
        if setupTicks u + 8 + 8*t.val < i then Pilot.B.tag (encode φ t)
        else s.mem (p+t.val) := by
  obtain ⟨f, path, _, _, result, _⟩ := draw_segment high pos e live placed
  obtain ⟨φ, _, rest⟩ := path.prefix_return hi hy
  refine ⟨φ, f φ, rest, result φ, fun t => ?_⟩
  split
  · rename_i past
    let E := (writes u n p).erase (p+t.val)
    have wr : WritePrefix P y (ticks u n - i) E := by
      intro j hj x hx ok op fetch a hit
      have earlier : x ∈ (run P (i+j) s).support := by
        rw [LinftySVP.Algorithm.run_add]
        exact (PMF.mem_support_bind_iff ..).mpr ⟨y, hy, hx⟩
      have inside : i+j < ticks u n := by omega
      refine Finset.mem_erase.mpr ⟨?_, path.writes _ inside x earlier ok op fetch a hit⟩
      intro eq
      have cell : WritesCell P x a := ⟨op, fetch, hit⟩
      obtain ⟨v, _, step, addr⟩ :=
        (single_pass high pos e live placed _ inside x earlier ok a (by omega)).mp cell
      omega
    exact (wr.frame _ le_rfl _ rest (p+t.val) (by simp [E])).symm.trans ((result φ).tape t)
  · rename_i pending
    exact before_store high pos e live placed t (Nat.le_of_not_gt pending) hy

#print axioms code
#print axioms program
#print axioms tapeText
#print axioms setup_runs
#print axioms finish_runs
#print axioms physical_run
#print axioms front_end
#print axioms descriptor_return
#print axioms draw_segment
#print axioms draw_after
#print axioms physical_coins
#print axioms single_pass
#print axioms partial_tape
#print axioms zero_bits
#print axioms rank_zero
#print axioms placement_test

end CVPRelease.BucketDraw
