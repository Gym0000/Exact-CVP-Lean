import ReleaseSpec
import Mathlib
import ExactCVP.ReleaseMetricFactorOrthogonal

/-!
# Rational square inputs for the Euclidean shortest vector problem

`factorization` supplies strictly positive pivots and an invertible rational
change of coordinates for a full-column-rank rectangular basis. The exact
identity is **weighted**. A rational square input can use positive rational
multipliers whose squares approximate the weights from below.

`square` implements this row scaling. `perturbation` gives its guarantee in
the original integer coefficient coordinates, with only one relative loss
across the entire squared length. Choosing the multipliers and using an
integer gap to transfer optimality are separate steps.

`exists_factorization_with_perturbation` packages both results with a
single pair of witnesses, independent of the choice of approximation.
-/

namespace CVPRelease.MetricFactor

open Matrix CVPBase.Distance

variable {m n : ℕ}

/-- Determinant of the row-scaled transform, including the empty product. -/
theorem square_det (B : Spec.Basis m n) (a : Fin n → ℚ) :
    (square B a).det = ∏ i, a i := by
  rw [square_eq, det_mul, det_diagonal, R_det, mul_one]

/-- No rank assumption on the rectangular matrix is needed for this step. -/
theorem square_fullRank_of_ne_zero (B : Spec.Basis m n) {a : Fin n → ℚ}
    (ha : ∀ i, a i ≠ 0) : LinearIndependent ℚ (square B a).col := by
  apply linearIndependent_cols_of_isUnit
  rw [isUnit_iff_isUnit_det, square_det, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => ha i

theorem square_fullRank (B : Spec.Basis m n) {a : Fin n → ℚ} (ha : ∀ i, 0 < a i) :
    LinearIndependent ℚ (square B a).col :=
  square_fullRank_of_ne_zero B fun i => (ha i).ne'

/-- Row scaling replaces each pivot by the square of the corresponding multiplier. -/
theorem square_norm_eq (B : Spec.Basis m n) (a z : Fin n → ℚ) :
    ∑ i, ((square B a).mulVec z i) ^ 2 =
      ∑ i, a i ^ 2 * ((factor B).R.mulVec z i) ^ 2 := by
  rw [square_eq, ← mulVec_mulVec]
  simp only [mulVec_diagonal, mul_pow]

/-- Each coordinate contributes a nonnegative square. The same relative
bounds therefore hold for the sum, without a loss depending on the rank. -/
theorem norm_bounds (B : Spec.Basis m n) {ε : ℚ} {a : Fin n → ℚ}
    (h : ∀ i, (1 - ε) * (factor B).d i ≤ a i ^ 2 ∧ a i ^ 2 ≤ (factor B).d i)
    (z : Fin n → ℚ) :
    (1 - ε) * (∑ i, (B.mulVec z i) ^ 2) ≤ ∑ i, ((square B a).mulVec z i) ^ 2 ∧
      (∑ i, ((square B a).mulVec z i) ^ 2) ≤ ∑ i, (B.mulVec z i) ^ 2 := by
  rw [norm_eq B, square_norm_eq, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h i).1 (sq_nonneg _)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).2 (sq_nonneg _)

/-- The public squared distance at the zero target is the rational squared
length after casting each integer coefficient. -/
theorem squared_zero_eq (B : Spec.Basis m n) (z : Spec.Coeff n) :
    squared B 0 z = ∑ i, (B.mulVec (fun j => (z j : ℚ)) i) ^ 2 := by
  simp only [squared, Pi.zero_apply, sub_zero, Matrix.mulVec, dotProduct]

/-- Exact weighted formula in the coefficient type of the release specification. -/
theorem squared_eq (B : Spec.Basis m n) (z : Spec.Coeff n) :
    squared B 0 z = ∑ i, (factor B).d i *
      ((factor B).R.mulVec (fun j => (z j : ℚ)) i) ^ 2 := by
  rw [squared_zero_eq, norm_eq B]

theorem squared_bounds (B : Spec.Basis m n) {ε : ℚ} {a : Fin n → ℚ}
    (h : ∀ i, (1 - ε) * (factor B).d i ≤ a i ^ 2 ∧ a i ^ 2 ≤ (factor B).d i)
    (z : Spec.Coeff n) :
    (1 - ε) * squared B 0 z ≤ squared (square B a) 0 z ∧
      squared (square B a) 0 z ≤ squared B 0 z := by
  rw [squared_zero_eq B, squared_zero_eq (square B a)]
  exact norm_bounds B h _

/-- The executable square request is full rank and the two metric bounds
hold simultaneously for all integer coefficients, including zero. -/
theorem perturbation (B : Spec.Basis m n) {ε : ℚ} {a : Fin n → ℚ}
    (ha : ∀ i, 0 < a i)
    (h : ∀ i, (1 - ε) * (factor B).d i ≤ a i ^ 2 ∧ a i ^ 2 ≤ (factor B).d i) :
    LinearIndependent ℚ (square B a).col ∧
      ∀ z : Spec.Coeff n, (1 - ε) * squared B 0 z ≤ squared (square B a) 0 z ∧
        squared (square B a) 0 z ≤ squared B 0 z :=
  ⟨square_fullRank B ha, squared_bounds B h⟩

/-- Matrix-product form with the lower and upper estimates supplied separately. -/
theorem perturbation_diagonal (B : Spec.Basis m n) (ε : ℚ) (a : Fin n → ℚ)
    (ha : ∀ i, 0 < a i)
    (lo : ∀ i, (1 - ε) * (factor B).d i ≤ a i ^ 2)
    (hi : ∀ i, a i ^ 2 ≤ (factor B).d i) :
    let Q := diagonal a * (factor B).R
    LinearIndependent ℚ Q.col ∧
      ∀ z : Spec.Coeff n, (1 - ε) * squared B 0 z ≤ squared Q 0 z ∧
        squared Q 0 z ≤ squared B 0 z := by
  simpa only [square_eq] using
    perturbation B (ε := ε) ha (fun i => ⟨lo i, hi i⟩)

/-- The same pivots and coordinate transform work for all rational tolerances
and all choices of positive multipliers meeting the coordinate bounds. -/
theorem exists_factorization_with_perturbation {B : Spec.Basis m n}
    (hB : LinearIndependent ℚ B.col) :
    ∃ (d : Fin n → ℚ) (R : Spec.Basis n n),
      (∀ i, 0 < d i) ∧ LinearIndependent ℚ R.col ∧
      (∀ z : Fin n → ℚ, ∑ i, (B.mulVec z i) ^ 2 = ∑ i, d i * (R.mulVec z i) ^ 2) ∧
      ∀ (ε : ℚ) (a : Fin n → ℚ), (∀ i, 0 < a i) →
        (∀ i, (1 - ε) * d i ≤ a i ^ 2 ∧ a i ^ 2 ≤ d i) →
        let Q := diagonal a * R
        LinearIndependent ℚ Q.col ∧
          ∀ z : Spec.Coeff n, (1 - ε) * squared B 0 z ≤ squared Q 0 z ∧
            squared Q 0 z ≤ squared B 0 z := by
  obtain ⟨hd, hR, heq⟩ := factorization hB
  refine ⟨(factor B).d, (factor B).R, hd, hR, heq, ?_⟩
  intro ε a ha h
  exact perturbation_diagonal B ε a ha (fun i => (h i).1) (fun i => (h i).2)

end CVPRelease.MetricFactor
