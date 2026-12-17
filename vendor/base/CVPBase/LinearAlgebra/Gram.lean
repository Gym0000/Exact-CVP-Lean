/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.LinearAlgebra.CauchyBinet
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Gram determinants over ordered fields

The number of columns is unrestricted. In particular, the Gram determinant
vanishes for a dependent presentation, including a repeated generator.
Adapted from Yiming Gao and Honggang Hu, `RSA/LinAlg/CauchyBinet.lean`
and `RSA/LinAlg/LatDet.lean`, Apache-2.0. See `NOTICE.md`.
-/

public section

namespace CVPBase
open scoped Matrix

variable {ι κ μ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

section Ring
variable [CommRing R]

/-- Reordering columns conjugates the Gram matrix by a permutation. -/
theorem gram_det_reindex [Fintype μ] [DecidableEq μ] (A : Matrix ι κ R) (e : μ ≃ κ) :
    ((A.submatrix id e)ᵀ * A.submatrix id e).det = (Aᵀ * A).det := by
  rw [← Matrix.det_submatrix_equiv_self e (Aᵀ * A),
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.transpose_submatrix]

/-- Changing generators by a square matrix multiplies the Gram determinant
by the square of its determinant. -/
theorem gram_det_mul_right (A : Matrix ι κ R) (C : Matrix κ κ R) :
    ((A * C)ᵀ * (A * C)).det = (Aᵀ * A).det * C.det ^ 2 := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose, pow_two]
  ac_rfl

/-- Nonnegativity follows by summing squares of minors after numbering rows and columns. -/
theorem gram_det_nonneg [LinearOrder R] [IsStrictOrderedRing R] (A : Matrix ι κ R) :
    0 ≤ (Aᵀ * A).det := by
  let rows := (Fintype.equivFin ι).symm
  let cols := (Fintype.equivFin κ).symm
  rw [← Matrix.det_submatrix_equiv_self cols (Aᵀ * A),
    Matrix.submatrix_mul _ _ _ rows _ rows.bijective, ← Matrix.transpose_submatrix,
    det_gram_eq_sum_sq_minors]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end Ring

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix ι κ R}

/-- Over an ordered field the Gram matrix is nonsingular exactly for independent columns. -/
theorem gram_det_ne_zero_iff :
    (Aᵀ * A).det ≠ 0 ↔ LinearIndependent R A.col := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit, ← Matrix.mulVec_injective_iff]
  change Function.Injective (Aᵀ * A).mulVecLin ↔ Function.Injective A.mulVecLin
  rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self]

/-- Strict positivity detects independent columns, including the empty family. -/
theorem gram_det_pos_iff :
    0 < (Aᵀ * A).det ↔ LinearIndependent R A.col := by
  rw [← gram_det_ne_zero_iff]
  exact (gram_det_nonneg A).lt_iff_ne.trans ne_comm

end CVPBase
