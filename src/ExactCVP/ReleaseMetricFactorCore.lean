import ExactCVP.ReleaseMetricFactorArithmetic

/-!
# Rational column elimination

At each step the first column is set aside. Subtract its projection from
each later column and recurse on those residuals. Keeping the column itself
instead of dividing it by its length makes every entry rational.

The output includes the orthogonal columns `U`, their squared lengths `d`,
and a unit upper triangular matrix `R` expressing the original columns in
these coordinates. All three are defined even for a singular input.
-/

namespace CVPRelease.MetricFactor

open Matrix
open Arithmetic (first prepend dot)

variable {m n : ℕ}

/-- Data returned by elimination, independent of any rank certificate. -/
structure Factors (m n : ℕ) where
  d : Fin n → ℚ
  R : Spec.Basis n n
  U : Spec.Basis m n

/-- Squared length of the leading column. -/
def pivot (B : Spec.Basis m (n + 1)) : ℚ :=
  dot (fun i => B i first) (fun i => B i first)

/-- Coefficient of the leading column in the projection of a later one. -/
def projection (B : Spec.Basis m (n + 1)) (j : Fin n) : ℚ :=
  Arithmetic.div (dot (fun i => B i first) (fun i => B i j.succ)) (pivot B)

/-- The later columns after subtracting their projections. -/
def residual (B : Spec.Basis m (n + 1)) : Spec.Basis m n :=
  fun i j => Arithmetic.sub (B i j.succ) (Arithmetic.mul (B i first) (projection B j))

/-- Rational Gram-Schmidt without normalization, by the number of columns.
The first row of `R` records the leading coordinate and all projection
coefficients. Every remaining row has a leading zero. -/
def factor : {k : ℕ} → Spec.Basis m k → Factors m k
  | 0, _ =>
    { d := fun _ => Arithmetic.zero
      R := fun _ _ => Arithmetic.zero
      U := fun _ _ => Arithmetic.zero }
  | _ + 1, B =>
    let F := factor (residual B)
    { d := prepend (pivot B) F.d
      R := prepend (prepend Arithmetic.one (projection B))
        (fun i => prepend Arithmetic.zero (F.R i))
      U := fun i => prepend (B i first) (F.U i) }

/-- Executable row scaling for the rational square request. -/
def square (B : Spec.Basis m n) (a : Fin n → ℚ) : Spec.Basis n n :=
  let R := (factor B).R
  fun i j => Arithmetic.mul (a i) (R i j)

theorem square_eq (B : Spec.Basis m n) (a : Fin n → ℚ) :
    square B a = diagonal a * (factor B).R := by
  ext i j
  rw [diagonal_mul]
  exact Arithmetic.mul_eq _ _

section Step

variable (B : Spec.Basis m (n + 1))

theorem pivot_eq : pivot B = B.col 0 ⬝ᵥ B.col 0 :=
  Arithmetic.dot_eq _ _

theorem projection_eq (j : Fin n) :
    projection B j = (B.col 0 ⬝ᵥ B.col j.succ) / pivot B := by
  rw [projection, Arithmetic.div_eq, Arithmetic.dot_eq]
  rfl

theorem residual_apply (i : Fin m) (j : Fin n) :
    residual B i j = B i j.succ - B i 0 * projection B j := by
  rw [residual, Arithmetic.sub_eq, Arithmetic.mul_eq, Arithmetic.first_eq]

theorem d_zero : (factor B).d 0 = pivot B := rfl

theorem d_succ (j : Fin n) : (factor B).d j.succ = (factor (residual B)).d j := rfl

theorem R_zero_zero : (factor B).R 0 0 = 1 := rfl

theorem R_zero_succ (j : Fin n) : (factor B).R 0 j.succ = projection B j := rfl

theorem R_succ_zero (i : Fin n) : (factor B).R i.succ 0 = 0 := rfl

theorem R_succ_succ (i j : Fin n) :
    (factor B).R i.succ j.succ = (factor (residual B)).R i j := rfl

theorem U_zero (i : Fin m) : (factor B).U i 0 = B i 0 := rfl

theorem U_succ (i : Fin m) (j : Fin n) :
    (factor B).U i j.succ = (factor (residual B)).U i j := rfl

/-- The zero-pivot case is harmless since the entire leading column vanishes. -/
theorem residual_orthogonal (j : Fin n) :
    B.col 0 ⬝ᵥ (residual B).col j = 0 := by
  by_cases h : pivot B = 0
  · rw [pivot_eq, dotProduct_self_eq_zero] at h
    rw [h, zero_dotProduct]
  have col : (residual B).col j = B.col j.succ - projection B j • B.col 0 := by
    funext i
    simp only [col_apply, residual_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm (projection B j)]
  rw [col, dotProduct_sub, dotProduct_smul, smul_eq_mul, ← pivot_eq, projection_eq,
    div_mul_cancel₀ _ h, sub_self]

end Step

/-- The transformation is triangular even without a rank assumption. -/
theorem R_upper (B : Spec.Basis m n) : (factor B).R.IsUpperTriangular := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i j h
    change j < i at h
    cases i using Fin.cases with
    | zero => exact (Fin.not_lt_zero j h).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact R_succ_zero B i
      | succ j => exact ih (residual B) (Fin.succ_lt_succ_iff.mp h)

theorem R_diag (B : Spec.Basis m n) (i : Fin n) : (factor B).R i i = 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact R_zero_zero B
    | succ i => exact ih (residual B) i

/-- In particular the change of coordinates has determinant one in rank zero as well. -/
theorem R_det (B : Spec.Basis m n) : (factor B).R.det = 1 := by
  rw [det_of_isUpperTriangular (R_upper B)]
  simp [R_diag]

theorem R_isUnit (B : Spec.Basis m n) : IsUnit (factor B).R := by
  rw [isUnit_iff_isUnit_det, R_det]
  exact isUnit_one

theorem R_fullRank (B : Spec.Basis m n) : LinearIndependent ℚ (factor B).R.col :=
  linearIndependent_cols_of_isUnit (R_isUnit B)

/-- Reconstruction holds entrywise, including when a projection had zero pivot. -/
theorem reconstruct (B : Spec.Basis m n) : (factor B).U * (factor B).R = B := by
  induction n with
  | zero => ext i j; exact Fin.elim0 j
  | succ n ih =>
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    cases j using Fin.cases with
    | zero => simp [U_zero, R_zero_zero, R_succ_zero]
    | succ j =>
      simp only [U_zero, R_zero_succ, U_succ, R_succ_succ, ← Matrix.mul_apply, ih, residual_apply]
      exact add_sub_cancel _ _

end CVPRelease.MetricFactor
