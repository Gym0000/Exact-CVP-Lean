import ExactCVP.ReleaseTwice
import ExactCVP.ReleaseRationalChartArithmetic

/-!
# The input-basis half-shifts

A tape has one bit per column, independent of the ambient dimension.
Only integer and exact rational operations occur in the two queries.
-/

namespace CVPRelease.ActualTags

open Spec RationalChart CVP.FixedMoves CVP.ListCard CVP.ParityMass

variable {p n : ℕ}

/-- Lift each bit to its integer value in the original column order. -/
def bitLift (w : Fin n → Bool) : Coeff n :=
  fun j => bif w j then 1 else 0

theorem bitLift_binary (w : Fin n → Bool) (j : Fin n) :
    bitLift w j = 0 ∨ bitLift w j = 1 := by
  unfold bitLift
  cases w j <;> simp

theorem bitLift_injective : Function.Injective (bitLift (n := n)) := by
  intro w v e
  funext j
  have h := congrFun e j
  unfold bitLift at h
  cases hw : w j <;> cases hv : v j <;> simp_all only [Bool.cond_false, Bool.cond_true,
    zero_ne_one, one_ne_zero]

variable (B : Basis p n) (t : Fin p → ℚ)

/-- Compute one query by subtracting half of the selected column sum. -/
def shift (h : Coeff n) : Fin p → ℚ :=
  fun i => Exact.sub (t i) (Exact.div (Exact.point B h i) (Exact.integer 2))

/-- Both targets are computed from a single tape, with the same sign on the shift. -/
def queries (w : Fin n → Bool) : (Fin p → ℚ) × (Fin p → ℚ) :=
  let h := bitLift w
  (shift B t h, shift B (fun _ => Exact.zero) h)

theorem shift_eq (h : Coeff n) : shift B t h = Twice.shifted B t h := by
  funext i
  simp only [shift, Exact.sub_eq, Exact.div_eq, Exact.integer_eq, Exact.point_eq,
    Int.cast_ofNat, Twice.shifted]

theorem queries_eq (w : Fin n → Bool) :
    queries B t w = (Twice.shifted B t (bitLift w), Twice.shifted B 0 (bitLift w)) := by
  rw [queries, shift_eq, shift_eq]
  rfl

theorem origin_zero : origin (0 : Fin p → ℚ) = 0 := by
  ext i
  simp [origin]

/-- The origin is the negative target, so the shift adds half of the lattice point. -/
theorem origin_shifted (h : Coeff n) :
    origin (Twice.shifted B t h) = halfPoint (origin t) (point B h) := by
  apply PiLp.ext
  intro i
  simp only [origin, Twice.shifted, halfPoint, point, PiLp.neg_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat]
  ring

/-- In a sum of residuals the two half-shifts contribute one full coefficient. -/
theorem add_shifted (h a b : Coeff n) :
    residual B (Twice.shifted B t h) a + residual B (Twice.shifted B 0 h) b =
      residual B t (a + b + h) := by
  rw [← translate, ← translate, ← translate, origin_shifted, origin_shifted,
    origin_zero, Twice.point_add, Twice.point_add]
  unfold halfPoint
  module

#print axioms bitLift
#print axioms shift
#print axioms queries
#print axioms bitLift_binary
#print axioms bitLift_injective
#print axioms shift_eq
#print axioms queries_eq
#print axioms origin_zero
#print axioms origin_shifted
#print axioms add_shifted

end CVPRelease.ActualTags
