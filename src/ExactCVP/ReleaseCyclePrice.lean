import ExactCVP.ReleaseCycleRun
import ExactCVP.ReleaseVoteRate
import ExactCVP.ReleaseCyclePriceBlock
import ExactCVP.ReleaseCyclePricePhysical
import ExactCVP.ReleaseCyclePriceBoundary

/-!
# Full physical price of the signed search cycle

* `cap_eq` separates the initializer, each of the `28*h` visits and the
  final test and return. The linked service includes query construction,
  amplified calls, readback and cleanup.
* `padded_rate` bounds the time and ticks of `Cycle.cap`. The polynomial
  is displayed in `coefficient_eq`. The executable `factor` takes addresses
  directly. `padded_rate_at` only needs the solver bound at the side used.
* `physical` applies the estimate to the placed experiment, preserving
  both marginal laws, the frame and the probability of a correct result.
  `triangle_rate` chooses a common solver time bound and constant.
* `padded_hasRate` and `block_hasRate` account for rank and input length
  independently. For reciprocal savings, `blockCharge` computes integer
  fuel with the same rate, proved in `blockCharge_rate`.
* `physical_block` uses that fuel at arbitrary placement on resident
  signed tables. The next instruction belongs to the caller.
-/

namespace CVPRelease.CyclePrice

open CVP.Parameters LinftySVP.Algorithm CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open CVPRelease.Flow
open scoped ENNReal

/-- A single integer allowance for all signed inputs inside the given
widths. The guest decision contract concerns legal wires. The caller
supplies the resident encoding, layout and initial machine invariants.
All exits, including aborts, satisfy the three resource bounds. -/
theorem physical_block {H Z : Program} {s : State} {K w n f c d base dst tape p F : ℕ}
    {T : ℕ → ℕ} {δ : ℝ} (A B C : Edge (2 ^ block n))
    (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (hd : 0 < d) (hle : 1/(d:ℝ) ≤ min δ 1)
    (hf : addressBits F ≤ f) (hpc : addressBits s.pc ≤ c)
    (ha : TilePrice.EdgeWidth w A) (hb : TilePrice.EdgeWidth w B) (hc : TilePrice.EdgeWidth w C)
    (pl : Guest.Placed H s.pc (Cycle.code s.pc Z)) (live : s.halted = false) (wf : WellFormed s)
    (args : WalkInit.Input s.mem (encode A B C) base dst tape p F)
    (room : VoteEnter.Layout (2 ^ block n)
      (padSize (2 ^ block n) (height (encode A B C))) base dst p F) :
    let N := 2 ^ block n
    let h := height (encode A B C)
    let b := blockCharge K w n f c Z.length d
    let best := decode (Nat.two_pow_pos (block n)) (minimum (encode A B C) 0)
    (Cycle.cap Z s.pc N h base p F T).fits ⟨b, b⟩ ∧
    ∃ μ : PMF (Exit (Option (Coord N))),
      Segment H s b μ ∧ μ.map Exit.value = Signed.law Z T (Nat.two_pow_pos (block n)) A B C ∧
      μ.map (fun y => BlockABI.observe N y.state.mem) =
        Signed.law Z T (Nat.two_pow_pos (block n)) A B C ∧
      (∀ y ∈ μ.support, Cycle.End Z T s h base dst tape p F y ∧
        y.ticks ≤ b ∧ y.state.time ≤ s.time + b ∧ y.state.peak ≤ s.peak + 2*b) ∧
      Walk.First A B C best ∧
      (2:ℝ≥0∞)/3 ≤ μ.toOuterMeasure {y | Cycle.End Z T s h base dst tape p F y ∧
        BlockABI.observe N y.state.mem = some best ∧
        y.ticks ≤ b ∧ y.state.time ≤ s.time + b ∧ y.state.peak ≤ s.peak + 2*b} ∧
      run H b s = μ.bind (fun y => run H (b-y.ticks) y.state) := by
  intro N h b best
  have heightBound := TilePrice.height_encode_le ha hb hc
  rw [Nat.size_pow] at heightBound
  have fits := blockCharge_fits (n := n) (w := w) Z rate hd hle hf hpc heightBound room
  have within {y : Exit (Option (Coord N))} (e : Cycle.End Z T s h base dst tape p F y) :
      y.ticks ≤ b ∧ y.state.time ≤ s.time + b ∧ y.state.peak ≤ s.peak + 2*b := by
    have time : y.state.time ≤ s.time + b := e.time.trans (Nat.add_le_add_left fits.2 _)
    exact ⟨e.ticks.trans fits.1, time, e.peak.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left 2 (Nat.sub_le_iff_le_add'.mpr time)) _)⟩
  obtain ⟨μ, segment, law, read, valid, first, hit, resume⟩ :=
    Cycle.physical (Nat.two_pow_pos (block n)) A B C calls pl live wf args room
  refine ⟨fits, μ, segment.weaken fits.1, law, read, fun y hy =>
    ⟨valid y hy, within (valid y hy)⟩, first, hit.trans ?_, resume b fits.1⟩
  exact μ.toOuterMeasure_mono fun _ hy => ⟨hy.1.1, hy.1.2, within hy.1.1⟩

#print axioms WalkInit.code
#print axioms VoteEnter.linked
#print axioms WalkAdvance.code
#print axioms WalkFinish.code
#print axioms Cycle.code
#print axioms Cycle.cap
#print axioms coefficient
#print axioms factor
#print axioms blockCharge
#print axioms cap_eq
#print axioms padded_rate
#print axioms padded_rate_at
#print axioms task_rate
#print axioms triangle_rate
#print axioms physical
#print axioms padded_hasRate
#print axioms block_hasRate
#print axioms blockCharge_fits
#print axioms blockCharge_rate
#print axioms physical_block
#print axioms Boundary.zero_height
#print axioms Boundary.relocated_counters
#print axioms Boundary.rank_zero
#print axioms Boundary.height_limit
#print axioms Boundary.local_zero
#print axioms Boundary.rounding
#print axioms Boundary.tight_return

end CVPRelease.CyclePrice
