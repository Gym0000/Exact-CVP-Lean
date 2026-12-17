import ExactCVP.ReleaseTrialGate
import ExactCVP.ReleaseGridInput
import ExactCVP.ReleaseWarmClear
import ExactCVP.ReleaseColumnRAM
import ExactCVP.ReleaseCacheRAM
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseColdCacheGate
import ExactCVP.ReleaseColdCacheExample
import ExactCVP.ReleaseColdCacheAccess

/-!
# A single physical cold cache before the outer trials

The caller supplies the current canonical score matrix, target, scale,
dimensions and clean frontier. The two source addresses need not be
adjacent. With `l = m*n+m` the allocation is

* `[f,f+l)` for the columns and target at register 226,
* `[f+l,f+2*l)` for the final Gram columns and residual target,
* `[f+2*l,f+2*l+n*n+3*n+1)` for the chart at register 227.

Register 212 points past the last denominator. The caller retains every
word in [257,f) and registers 44–199, 220–224 and 231–255. The temporary
ownership of 220, 224 and 231 ends with explicit register transfers.

`release` gives the RAM contract for any placement. `accesses` and
`stores_exact` track the two packing scans. `Execution.once` identifies
the unique dynamic entry to the 163-instruction cache routine.
`Execution.bill` accounts for every tick in the host.

`from_positions` derives the entire entry convention and original-input
budgets from the live filtered state. `at_trials` specializes it to the
release compiler. `needed` discharges the corresponding prefix of
`TrialGate.Pending`, leaving the continuation starting at `entryPC`.
-/
namespace CVPRelease.ColdCache

open LinftySVP.Algorithm (State Program run WellFormed)
open LinftySVP.Algorithm.Structured (SameOutside At)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff cvpBits)
open GramScale (columns rhs)
open CVP.Parameters (Schedule Fits HasRate)
open Greedy (Tapes replay)
open LargeGate (Main)

variable {m n p q f : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {P : Program} {z : State}

/-- Standalone release. Arbitrary initial time, peak, low scratch, old
scale and old chart are allowed. Prefix bounds use the actual placement,
and the library and host judgments describe the same return memory. -/
theorem release (rank : z.mem 240 = (n : ℤ)) (rows : z.mem 241 = (m : ℤ))
    (scale : z.mem 220 = (Twice.inputDen B t : ℤ))
    (mat : z.mem 221 = (p : ℤ)) (vec : z.mem 222 = (q : ℤ)) (cur : z.mem 212 = (f : ℤ))
    (lp : 265 ≤ p) (lq : 265 ≤ q) (mp : p+m*n ≤ f) (vq : q+m ≤ f)
    (matrix : Edge.TableAt z.mem p (ScoreRAM.clearedX B t))
    (target : Edge.RowAt z.mem q (ScoreRAM.clearedV B t))
    (tail : Guest.Clean f z.mem) (full : LinearIndependent ℚ B.col)
    (live : z.halted = false) (here : At P z.pc (program z.pc)) :
    let w := width B t z.mem
    let k := ticks m n
    let E := writes f m n
    let T := cost m n w f.size z.pc.size
    ∃ y, Execution P z y p q f w B t ∧
      Runs (window f m n w) text z.mem k E (fun u => u = y.mem ∧ Output p q f B t z.mem u) ∧
      PrefixIn text z.mem k E ∧ SameOutside E z.mem y.mem ∧
      run P k z = PMF.pure y ∧ y.pc = z.pc + 239 ∧ y.halted = false ∧
      Chunks.Follows P z (prepareLog p q f B t) ∧
      (∀ j ≤ k, ∀ u ∈ (run P j z).support,
        (u.pc = z.pc+64 ↔ j = packTicks m n+10) ∧ Frame f m n z.mem u.mem) ∧
      CacheRAM.Stores P z k (chart f m n) n y.mem ∧
      y.mem 226 = (f : ℤ) ∧ y.mem 227 = (chart f m n : ℤ) ∧
      y.mem 212 = (finish f m n : ℤ) ∧ Guest.Clean (y.mem 212).toNat y.mem ∧
      GramRAM.Packed y.mem (y.mem 226).toNat (columns B t) (rhs B t) ∧
      CacheRAM.Materialized (y.mem 227).toNat (LevelReuse.prepare B t) y.mem ∧
      y.mem (CacheRAM.denominator (y.mem 227).toNat n) = y.mem 220 ∧
      y.mem 220 = (Twice.inputDen B t : ℤ) ∧
      (∀ i, held i → y.mem i = z.mem i) ∧ (∀ i, 257 ≤ i → i < f → y.mem i = z.mem i) ∧
      readBasis y.mem m n = B ∧ readTarget y.mem m n = t ∧
      DenomRAM.Billed P z y k ∧ k ≤ T ∧ y.time ≤ z.time + T ∧
      TapeRAM.PrefixSafe P z k T E ∧
      (WellFormed z → y.peak ≤ z.peak + extraSpace m n w f.size z.pc.size) ∧
      ∀ fuel, run P (k+fuel) z = run P fuel y := by
  intro w k E T
  have h : Input p q f B t z.mem :=
    ⟨rank, rows, scale, mat, vec, cur, lp, lq, mp, vq, matrix, target, tail⟩
  obtain ⟨y, r⟩ := placed h full live here
  have out := r.result
  obtain ⟨packed, cache, _, den, _, clean⟩ := out.read
  refine ⟨y, r, r.exactPath.runs ⟨rfl, out⟩, r.toCharged.prefixIn, r.frame,
    r.deterministic, r.next, r.live, accesses h live here,
    fun j hj u hu => ⟨r.once here hj hu, r.preserved j hj u hu⟩,
    r.stores, out.cols, out.cachePtr, out.cursor, clean, packed, cache, den, out.resident.scale,
    out.low, out.high, out.observed.2.1, out.observed.2.2, r.bill, ticks_cost ..,
    r.clock, r.safe, ?_, r.continue⟩
  intro wf
  have mem : y ∈ (run P k z).support := by rw [show run P k z = _ from r.deterministic]; simp
  have peak := (r.safe k le_rfl y mem).2.2.2.1
  rw [TapeRAM.baseline_eq wf] at peak
  exact peak

/-- The installed prefix works for all live position witnesses. The same
continuation can therefore be used on every supported greedy replay.
The three rates bound time, additional peak and the returned pointer width. -/
theorem at_trials {c : Schedule} {ρ δ : ℝ} (fit : Fits c ρ δ)
    (body : Main) (S Z : Program) :
    HasRate (price c (TrialGate.start S)) 0 ∧
    HasRate (spacePrice c (TrialGate.start S)) 0 ∧ HasRate (cursorBound c) 0 ∧
    ∀ {m n : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n} {us : List (Coeff n)} {z : State},
      LinearIndependent ℚ A.col → Positions.Ready c A t x us z → z.pc = TrialGate.start S →
      let H := compile body c S Z
      let L := (cvpBits A t).length
      ∃ y, Transition H c A t x us z y ∧ y.pc = entryPC S ∧
        Guest.Placed H y.pc (body c S Z y.pc) ∧
        FlagImage.Local H z y (price c (TrialGate.start S) n L) ∧
        (∀ T, Positions.walk (readBasis y.mem m n) (readTarget y.mem m n) y.mem c Z T =
          Positions.walk (replay A x n).basis t z.mem c Z T) ∧
        ∀ j ≤ ticks m n, ∀ u ∈ (run H j z).support,
          u.peak ≤ z.peak + spacePrice c (TrialGate.start S) n L ∧
          (u.pc = TrialGate.start S+64 ↔ j = packTicks m n+10) := by
  refine ⟨rate fit _, space_rate fit _, cursor_rate fit, ?_⟩
  intro m n A t x us z full r pc H L
  have site : Guest.Placed H z.pc (program z.pc) := by rw [pc]; exact (installed body c S Z).1
  obtain ⟨y, h⟩ := from_positions full r site
  have last : y.pc = entryPC S := by rw [h.pc, pc, entryPC]
  refine ⟨y, h, last, by rw [last]; exact (installed body c S Z).2.2,
    by rw [← pc]; exact h.path, h.observed_law Z, ?_⟩
  intro j hj u hu
  obtain ⟨_, _, _, exec⟩ := h.physical
  rw [← pc]
  exact ⟨h.peak j hj u hu, exec.once site hj hu⟩

#print axioms openOps
#print axioms callOps
#print axioms advanceOps
#print axioms returnOps
#print axioms WarmClear.transpose
#print axioms WarmClear.copy
#print axioms CacheRAM.fullProgram
#print axioms pack
#print axioms prepare
#print axioms close
#print axioms text
#print axioms program
#print axioms route
#print axioms compile
#print axioms clean
#print axioms length
#print axioms execute
#print axioms runs
#print axioms placed
#print axioms accesses
#print axioms stores_exact
#print axioms Execution.once
#print axioms release
#print axioms entry
#print axioms from_positions
#print axioms Ready.direct
#print axioms Transition.observed_law
#print axioms rate
#print axioms space_rate
#print axioms cursor_rate
#print axioms at_trials
#print axioms needed
#print axioms quantitative
#print axioms reduction
#print axioms Boundary.empty
#print axioms Boundary.zero_rank
#print axioms Boundary.relocated
#print axioms Boundary.large
end CVPRelease.ColdCache
