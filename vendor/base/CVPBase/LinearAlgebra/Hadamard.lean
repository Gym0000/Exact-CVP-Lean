/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.InnerProductSpace.Orientation

/-!
# Hadamard's inequality

Work in the real span of the vectors. For independent vectors the
orthonormal coordinate determinant is bounded by Mathlib's volume form
inequality. For dependent vectors the Gram determinant is zero.

The matrix applications generalize Yiming Gao and Honggang Hu,
`RSA/LinAlg/Hadamard.lean`, Apache-2.0. See `NOTICE.md`.
-/

public section

namespace CVPBase

open Module
open scoped Matrix

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Express the Gram determinant as a square in orthonormal coordinates. -/
theorem det_gram_eq_det_sq [Fintype κ] [DecidableEq κ] (e : OrthonormalBasis κ ℝ E)
    (v : κ → E) : (Matrix.gram ℝ v).det = (e.toBasis.det v) ^ 2 := by
  have coord : (Matrix.of fun i j => e.repr (v j) i) = e.toBasis.toMatrix v := by
    ext i j
    exact (e.coe_toBasis_repr_apply (v j) i).symm
  rw [Matrix.gram_eq_conjTranspose_mul e, coord, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.det_mul, Matrix.det_transpose, Basis.det_apply, pow_two]

private theorem hadamard_fin {n : ℕ} (v : Fin n → E) :
    (Matrix.gram ℝ v).det ≤ ∏ j, ‖v j‖ ^ 2 := by
  by_cases hv : LinearIndependent ℝ v
  · let V := Submodule.span ℝ (Set.range v)
    let b : Basis (Fin n) ℝ V := Basis.span hv
    have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
    have dim : finrank ℝ V = n := (finrank_eq_card_basis b).trans (Fintype.card_fin n)
    have : Fact (finrank ℝ V = n) := ⟨dim⟩
    let e := (stdOrthonormalBasis ℝ V).reindex (finCongr dim)
    have bound := e.toBasis.orientation.abs_volumeForm_apply_le b
    rw [e.toBasis.orientation.volumeForm_robust' e] at bound
    have hb (i : Fin n) : (b i : E) = v i := congrArg Subtype.val (Basis.span_apply hv i)
    have same : Matrix.gram ℝ v = Matrix.gram ℝ b := by
      ext i j
      simp only [Matrix.gram_apply, Submodule.coe_inner, hb]
    rw [same, det_gram_eq_det_sq e, ← sq_abs, Finset.prod_pow]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    simpa only [← Submodule.norm_coe, hb] using bound
  · have zero := not_ne_iff.mp (mt Matrix.det_gram_ne_zero_iff_linearIndependent.mp hv)
    rw [zero]
    exact Finset.prod_nonneg fun _ _ => sq_nonneg _

/-- Gram–Hadamard for any finite family of vectors in a real inner product space. -/
theorem det_gram_le_prod_norm_sq [Fintype κ] [DecidableEq κ] (v : κ → E) :
    (Matrix.gram ℝ v).det ≤ ∏ j, ‖v j‖ ^ 2 := by
  let e := (Fintype.equivFin κ).symm
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.submatrix_gram,
    ← Equiv.prod_comp e (fun j => ‖v j‖ ^ 2)]
  exact hadamard_fin _

variable [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Hadamard's bound in terms of the squared column lengths of a rectangular matrix. -/
theorem gram_det_le_prod (A : Matrix ι κ ℝ) :
    (Aᵀ * A).det ≤ ∏ j, ∑ i, A i j ^ 2 := by
  let v (j : κ) : EuclideanSpace ℝ ι := WithLp.toLp 2 (Aᵀ j)
  have h : Matrix.gram ℝ v = Aᵀ * A := by
    ext i j
    simpa only [Matrix.gram_apply, v, Matrix.conjTranspose_eq_transpose_of_trivial]
      using inner_matrix_col_col A A i j
  rw [← h]
  simpa only [EuclideanSpace.real_norm_sq_eq, v, PiLp.toLp_apply, Matrix.transpose_apply]
    using det_gram_le_prod_norm_sq v

/-- The absolute determinant of a real square matrix is bounded by the product of column lengths. -/
theorem abs_det_le_prod_col (A : Matrix κ κ ℝ) :
    |A.det| ≤ ∏ j, Real.sqrt (∑ i, A i j ^ 2) := by
  have h := Real.sqrt_le_sqrt (gram_det_le_prod A)
  rw [Matrix.det_mul, Matrix.det_transpose, ← pow_two, Real.sqrt_sq_eq_abs,
    Real.sqrt_prod _ (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
  exact h

/-- The row-length version applies in particular to square submatrices. -/
theorem abs_det_le_prod_row (A : Matrix κ κ ℝ) :
    |A.det| ≤ ∏ i, Real.sqrt (∑ j, A i j ^ 2) := by
  simpa only [Matrix.det_transpose, Matrix.transpose_apply] using abs_det_le_prod_col Aᵀ

/-- Hadamard for an integer determinant with lengths evaluated over the reals. -/
theorem abs_det_le_prod_row_int (A : Matrix κ κ ℤ) :
    |(A.det : ℝ)| ≤ ∏ i, Real.sqrt (∑ j, (A i j : ℝ) ^ 2) := by
  have hd : (A.map (Int.castRingHom ℝ)).det = (A.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det A).symm
  have h := abs_det_le_prod_row (A.map (Int.castRingHom ℝ))
  rw [hd] at h
  exact h

end CVPBase
