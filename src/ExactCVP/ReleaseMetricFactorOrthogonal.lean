import ExactCVP.ReleaseMetricFactorCore

/-!
# Correctness of the rational factorization

Reconstruction and invertibility of `R` transport every orthogonality
relation on the residual columns to their recursively computed columns.
Consequently `Uᵀ * U` is diagonal and the metric pulls back along `R`.
Only strict positivity of the pivots needs full column rank.
-/

namespace CVPRelease.MetricFactor

open Matrix

variable {m n : ℕ}

/-- Annihilating the original columns is equivalent to annihilating their
orthogonalization, since the right factor is invertible. -/
theorem orthogonal_to_U_iff (B : Spec.Basis m n) (v : Fin m → ℚ) :
    (∀ j, v ⬝ᵥ (factor B).U.col j = 0) ↔ ∀ j, v ⬝ᵥ B.col j = 0 := by
  have equiv : v ᵥ* (factor B).U = 0 ↔ v ᵥ* B = 0 := by
    rw [← (vecMul_injective_of_isUnit (R_isUnit B)).eq_iff, vecMul_vecMul, reconstruct,
      zero_vecMul]
  exact ⟨fun h => congrFun (equiv.mp (funext h)), fun h => congrFun (equiv.mpr (funext h))⟩

theorem U_zero_dot_succ (B : Spec.Basis m (n + 1)) (j : Fin n) :
    (factor B).U.col 0 ⬝ᵥ (factor B).U.col j.succ = 0 :=
  (orthogonal_to_U_iff (residual B) (B.col 0)).mpr (residual_orthogonal B) j

/-- Pairwise dot products of the output columns, including self-products. -/
theorem U_dot (B : Spec.Basis m n) (i j : Fin n) :
    (factor B).U.col i ⬝ᵥ (factor B).U.col j = if i = j then (factor B).d i else 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases <;> cases j using Fin.cases
    · rw [ite_eq_left rfl, d_zero, pivot_eq]
      rfl
    · rw [ite_eq_right (Fin.succ_ne_zero _).symm]
      exact U_zero_dot_succ B _
    · rw [ite_eq_right (Fin.succ_ne_zero _), dotProduct_comm]
      exact U_zero_dot_succ B _
    · simp only [Fin.succ_inj, d_succ]
      exact ih (residual B) _ _

theorem U_orthogonal (B : Spec.Basis m n) {i j : Fin n} (h : i ≠ j) :
    (factor B).U.col i ⬝ᵥ (factor B).U.col j = 0 := by
  rw [U_dot, ite_eq_right h]

theorem d_eq (B : Spec.Basis m n) (i : Fin n) :
    (factor B).d i = (factor B).U.col i ⬝ᵥ (factor B).U.col i := by
  rw [U_dot, ite_eq_left rfl]

theorem U_gram (B : Spec.Basis m n) :
    (factor B).Uᵀ * (factor B).U = diagonal (factor B).d := by
  ext i j
  rw [diagonal_apply]
  exact U_dot B i j

/-- The Gram matrix identity avoids any square roots of rational pivots. -/
theorem gram (B : Spec.Basis m n) :
    Bᵀ * B = (factor B).Rᵀ * diagonal (factor B).d * (factor B).R := by
  calc
    Bᵀ * B = ((factor B).U * (factor B).R)ᵀ * ((factor B).U * (factor B).R) := by
      rw [reconstruct]
    _ = _ := by
      rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (factor B).Uᵀ, U_gram]

/-- The whole rational bilinear form is preserved in weighted coordinates. -/
theorem inner_eq (B : Spec.Basis m n) (x y : Fin n → ℚ) :
    (B *ᵥ x) ⬝ᵥ (B *ᵥ y) =
      ∑ i, (factor B).d i * (((factor B).R *ᵥ x) i * ((factor B).R *ᵥ y) i) := by
  calc
    _ = y ⬝ᵥ ((Bᵀ * B) *ᵥ x) := by
      rw [← mulVec_mulVec, dotProduct_transpose_mulVec]
    _ = (diagonal (factor B).d *ᵥ ((factor B).R *ᵥ x)) ⬝ᵥ ((factor B).R *ᵥ y) := by
      rw [gram, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_transpose_mulVec, ← mulVec_mulVec]
    _ = _ := by simp only [dotProduct, mulVec_diagonal, mul_assoc]

/-- Exact squared length for every rational coefficient vector. -/
theorem norm_eq (B : Spec.Basis m n) (z : Fin n → ℚ) :
    ∑ i, (B.mulVec z i) ^ 2 = ∑ i, (factor B).d i * ((factor B).R.mulVec z i) ^ 2 := by
  simpa only [dotProduct, sq] using inner_eq B z z

theorem U_fullRank {B : Spec.Basis m n} (hB : LinearIndependent ℚ B.col) :
    LinearIndependent ℚ (factor B).U.col := by
  apply mulVec_injective_iff.mp
  intro x y h
  have onto := mulVec_surjective_iff_isUnit.mpr (R_isUnit B)
  obtain ⟨v, rfl⟩ := onto x
  obtain ⟨w, rfl⟩ := onto y
  rw [mulVec_mulVec, reconstruct, mulVec_mulVec, reconstruct] at h
  rw [mulVec_injective_iff.mpr hB h]

theorem d_nonneg (B : Spec.Basis m n) (i : Fin n) : 0 ≤ (factor B).d i := by
  rw [d_eq, dotProduct]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- Independent columns ensure none of the orthogonal columns vanishes. -/
theorem d_pos {B : Spec.Basis m n} (hB : LinearIndependent ℚ B.col) (i : Fin n) :
    0 < (factor B).d i := by
  refine (d_nonneg B i).lt_of_ne' ?_
  rw [d_eq, Ne, dotProduct_self_eq_zero]
  exact (U_fullRank hB).ne_zero i

/-- The computed factors satisfy the exact rectangular-to-square metric contract. -/
theorem factorization {B : Spec.Basis m n} (hB : LinearIndependent ℚ B.col) :
    (∀ i, 0 < (factor B).d i) ∧ LinearIndependent ℚ (factor B).R.col ∧
      ∀ z : Fin n → ℚ, ∑ i, (B.mulVec z i) ^ 2 =
        ∑ i, (factor B).d i * ((factor B).R.mulVec z i) ^ 2 :=
  ⟨d_pos hB, R_fullRank B, norm_eq B⟩

/-- Existential form for callers that do not need the implementation. -/
theorem exists_factorization {B : Spec.Basis m n} (hB : LinearIndependent ℚ B.col) :
    ∃ (d : Fin n → ℚ) (R : Spec.Basis n n), (∀ i, 0 < d i) ∧ LinearIndependent ℚ R.col ∧
      ∀ z : Fin n → ℚ, ∑ i, (B.mulVec z i) ^ 2 = ∑ i, d i * (R.mulVec z i) ^ 2 :=
  ⟨(factor B).d, (factor B).R, factorization hB⟩

end CVPRelease.MetricFactor
