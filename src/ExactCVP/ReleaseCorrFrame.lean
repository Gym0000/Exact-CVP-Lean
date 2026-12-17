import ExactCVP.ReleaseCorrection
import ExactCVP.ReleaseCorrFrameDouble

/-!
# Correction on a reusable arena

* `strengthen` refines a supplied `Correction.Execution` in place.
  `run_caller` constructs one with the original caller hypotheses.
* `Framed.writePrefix` bounds all destinations by `footprint`. Use
  `Framed.interval_prefix` for just the register bank and one arena.
  `Framed.gap`, `Framed.during` and `Framed.outside` cover intermediate
  clocks, cost bounds and the final frame.
* `run_framed` exposes the original execution together with the two
  frames and exclusion of even indirect reads. `Framed.perturb` allows
  simultaneous changes of every gap word without changing elapsed time.
* `Framed.headers`, `Framed.words`, `Framed.again` and `Framed.then_call`
  use the new frame with the RAM library and continuing host.
* `dirty_run` provides a witness for any rectangular instance and base.
  `zero_cap`, `zero_dimension`, `empty_high` and `double_high` cover physical boundaries.
-/

namespace CVPRelease.CorrFrame

open LinftySVP.Algorithm (Program State run)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered (AtSteps)
open CVPBase.Distance.Rows (Layout)
open Correction (Execution Ready caller count extent addressLength)
open CVP.ResidentPack (coeffWidth)

variable {m n base cp up cap k D g v A : ℕ} {l : Layout} {s z : State} {P : Program}
    {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c : Fin n → ℤ}
    {us : List (Fin n → ℤ)}

/-- A convenient coarsening for a caller that owns the entire arena. -/
theorem Framed.interval_prefix (r : Framed P s B t c us l base cp up cap k z D g v A) :
    WritePrefix P s k (Finset.range 30 ∪ Finset.Ico base (cp+n)) := by
  intro j hj y hy live i get d hit
  have low := r.writePrefix j hj y hy live i get d hit
  have high := Finset.mem_range.mp (r.writes j hj y hy live i get d hit)
  rcases lt_or_ge d 30 with lt | ge
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr lt)
  · have hd : base ≤ d := le_of_not_gt (fun lt => gap_outside r.next ge lt low)
    exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hd, high⟩)

/-- Complete caller contract for arbitrary placement. The inclusive
prefix observation and the write and access bounds concern the very
same execution as the charged correction result. -/
theorem run_framed (place : At P s.pc (caller s.pc)) (live : s.halted = false)
    (h : Ready B t c us l base cp up s.mem) (room : base+count us+9 < l.coeff)
    (reg : s.mem 28 = ↑cap) :
    ∃ k z, Execution P s B t c us l base cp up cap k z
        (extent m n (count us) l cp up) (Spec.cvpBits B t).length (coeffWidth c us)
        (addressLength s.pc m n (count us) l cp up) ∧
      WritePrefix P s k (footprint base (count us) n l.coeff cp) ∧
      WritePrefix P s k (Finset.range 30 ∪ Finset.Ico base (cp+n)) ∧
      AtSteps P k s (Avoids base) ∧
      SameOutside (footprint base (count us) n l.coeff cp) s.mem z.mem ∧
      (∀ i, 30 ≤ i → i < base → z.mem i = s.mem i) ∧
      ∀ j ≤ k, ∀ y ∈ (run P j s).support,
        SameOutside (footprint base (count us) n l.coeff cp) s.mem y.mem ∧
        (∀ i, 30 ≤ i → i < base → y.mem i = s.mem i) ∧
        (∀ i, cp+n ≤ i → y.mem i = s.mem i) := by
  obtain ⟨k, z, r, miss⟩ := run_isolated place live h room reg
  refine ⟨k, z, r.toExecution, r.writePrefix, r.interval_prefix, miss, r.outside,
    r.final_gap, fun j le y hy => ⟨r.writePrefix.frame j le y hy, r.gap le hy, ?_⟩⟩
  exact fun i hi => r.writes.frame j le y hy i (by simp [hi])

end CVPRelease.CorrFrame

#print axioms CVPRelease.Correction.ops
#print axioms CVPRelease.Correction.transfer
#print axioms CVPRelease.Correction.save
#print axioms CVPRelease.Correction.refill
#print axioms CVPRelease.Correction.restore
#print axioms CVPRelease.Correction.part
#print axioms CVPRelease.Correction.code
#print axioms CVPRelease.Correction.once
#print axioms CVPRelease.Correction.caller
#print axioms CVPRelease.Correction.transfer_runs
#print axioms CVPRelease.CorrFrame.Arena.checked
#print axioms CVPRelease.CorrFrame.body_prefix
#print axioms CVPRelease.CorrFrame.strengthen
#print axioms CVPRelease.CorrFrame.run_caller
#print axioms CVPRelease.CorrFrame.run_framed
#print axioms CVPRelease.CorrFrame.Framed.interval_prefix
#print axioms CVPRelease.CorrFrame.Framed.gap
#print axioms CVPRelease.CorrFrame.Framed.final_gap
#print axioms CVPRelease.CorrFrame.Framed.outside
#print axioms CVPRelease.CorrFrame.Framed.perturb
#print axioms CVPRelease.CorrFrame.Framed.then_call
#print axioms CVPRelease.CorrFrame.dirty_run
#print axioms CVPRelease.CorrFrame.zero_cap
#print axioms CVPRelease.CorrFrame.zero_dimension
#print axioms CVPRelease.CorrFrame.empty_high
#print axioms CVPRelease.CorrFrame.double_high
