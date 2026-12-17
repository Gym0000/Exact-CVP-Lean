import ExactCVP.ReleaseListRise
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseFuelRate
import ExactCVP.ReleaseTrialStock
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseRoundRate
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseRootReturn

/-!
# Widths of the lists entering correction

The public length is measured before preprocessing. The membership used
below is in the raw forest marginal, before either correction or trimming.
-/

namespace CVPRelease.ListData

open CVP.Parameters (Cost HasRate)
open Spec (Basis Coeff)
open RootReturn (Data)
open InputBounds (W)
open FinishRate (rowWidth)
open SpineBudget (Original coefficients)
open RecPlan (fair)

variable {m n L d a : ℕ} {A : Basis m n} {t : Fin m → ℚ} {r δ : ℚ}
    {back : List (Spine.Frame n)} {raw : List (Coeff n)}

/-- One allowance for every correction vector, including the full hot table. -/
def correction : Cost := fun _ L => W L

theorem correction_rate : HasRate correction 0 := InputBounds.W_rate

/-- The signed seed supplied to the descending program represents the
quotient of the two actual natural words in the descriptor. -/
theorem variance_eq (D : Data m n) :
    ListSpine.variance D = (D.x : ℚ) / D.y := by
  change ((D.x : ℤ) : ℚ) / ((D.y : ℤ) : ℚ) = _
  rw [Int.cast_natCast, Int.cast_natCast]

/-- The size bound counts all emitted occurrences, with no geometric
or success condition and even for a split that returns the empty list. -/
theorem raw_length (mem : raw ∈ (GeneralForest.run fair d A t r a
    (ForestInput.count n 4) 6).support) :
    raw.length ≤ ForestInput.count n 4 * Front.cap a d (Regime.pad n) := by
  rw [Front.cap, Regime.pad_eq, Nat.pow_eq]
  exact GeneralForest.length A t r mem

/-- Recover the joint witness for this precise output and bound each
coordinate there. No tests on a completed list are needed. -/
theorem raw_signed (cert : Original A t r δ d a L back)
    (mem : raw ∈ (GeneralForest.run fair d A t r a (ForestInput.count n 4) 6).support) :
    ∀ z ∈ raw, ∀ j, (z j).natAbs.size ≤ coefficients n L := by
  obtain ⟨h, joint⟩ := (SpineBudget.raw_iff cert.law cert.split (a := a) (zs := raw)).mp mem
  exact (cert.arithmetic cert.split joint).signed

/-- Both bounds on the very same raw list. The scan in rowWidth includes
repetitions, rows rejected by later tests and rows in overfull lists. -/
theorem raw_bounds (cert : Original A t r δ d a L back)
    (mem : raw ∈ (GeneralForest.run fair d A t r a (ForestInput.count n 4) 6).support) :
    raw.length ≤ ForestInput.count n 4 * Front.cap a d (Regime.pad n) ∧
    rowWidth raw ≤ coefficients n L :=
  ⟨raw_length mem, FinishRate.rowWidth_le.mpr (raw_signed cert mem)⟩

#print axioms correction
#print axioms correction_rate
#print axioms variance_eq
#print axioms raw_length
#print axioms raw_signed
#print axioms raw_bounds

end CVPRelease.ListData
