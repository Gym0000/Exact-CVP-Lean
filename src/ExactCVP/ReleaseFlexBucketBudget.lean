import ExactCVP.ReleaseFlexBucketResident

/-!
# Bit costs for arbitrary placement

The step count uses actual emission. The address window includes the
comparison operands even on rejection. Its size, and the size of the
largest program counter, enter only through logarithms.
-/

namespace CVPRelease.FlexBucket

open Pilot Pilot.R
open Pilot.Width

/-- Polynomial in the rank and the four binary logarithms. -/
def price (n lu lp lq lc : ℕ) :=
  100000 * (64 * (n + lu + lp + lq + 5) + lc + 11)^2 * (n+1) * (lu+1)

/-- Charge for a worker starting at pc and emitting exactly e pairs. -/
def bitCost (u n p Q pc e : ℕ) :=
  (u + e + 1) * price n (Nat.log 2 u) (Nat.log 2 p) (Nat.log 2 Q) (Nat.log 2 pc)

theorem size_log (v : ℕ) : v.size ≤ Nat.log 2 v + 1 :=
  Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) _)

/-- The fixed 258 instructions fit even at pc zero. -/
theorem pc_width (pc : ℕ) : (pc + 258).size ≤ Nat.log 2 pc + 10 := by
  have small := Nat.lt_pow_succ_log_self (by decide : 1 < 2) pc
  rw [Nat.size_le, show Nat.log 2 pc + 10 = Nat.log 2 pc + 1 + 9 by omega, pow_add]
  norm_num
  omega

variable {u n k : ℕ}

theorem steps_bound (good : Good u k) (e : ℕ) :
    coreSteps u n k e ≤ 200 * ((u+e+1)*(n+1)*(k+1)) := by
  have := good.buckets
  unfold coreSteps
  ring_nf
  omega

namespace Batch
variable (I : Batch u n k)

theorem address_width :
    I.win.hi.size ≤ 64 * (n + Nat.log 2 u + Nat.log 2 I.p + Nat.log 2 I.Q + 5) := by
  refine (Width.width u n I.allowance).trans ?_
  have := size_log u
  have := size_log I.p
  have := size_log I.Q
  unfold scale allowance
  omega

theorem unit_bound (pc : ℕ) :
    I.win.unit (pc+258) ≤
      500 * (64 * (n + Nat.log 2 u + Nat.log 2 I.p + Nat.log 2 I.Q + 5) +
        Nat.log 2 pc + 11)^2 := by
  have hi : (Width.ceiling u n I.allowance).size ≤
      64 * (n + Nat.log 2 u + Nat.log 2 I.p + Nat.log 2 I.Q + 5) := I.address_width
  have := pc_width pc
  apply (unit_price u n I.allowance (pc+258)).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  omega

/-- The polynomial bounds the library's actual per-instruction charge
times the full pilot step allowance. -/
theorem charge (good : Good u k) (pc : ℕ) :
    I.win.unit (pc+258) * coreSteps u n k I.emitted ≤
      bitCost u n I.p I.Q pc I.emitted := by
  apply (Nat.mul_le_mul (I.unit_bound pc) (steps_bound good _)).trans
  rw [show k+1 = Nat.log 2 u + 1 by rw [good.binary], bitCost, price]
  generalize 64 * (n + Nat.log 2 u + Nat.log 2 I.p + Nat.log 2 I.Q + 5) +
      Nat.log 2 pc + 11 = b
  exact le_of_eq (by ring)

end Batch

#print axioms price
#print axioms bitCost
#print axioms steps_bound
#print axioms Batch.address_width
#print axioms Batch.charge

end CVPRelease.FlexBucket
