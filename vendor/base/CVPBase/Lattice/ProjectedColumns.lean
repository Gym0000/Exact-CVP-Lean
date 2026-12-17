/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.OrthogonalQuotient
public import CVPBase.LinearAlgebra.Gram
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Projecting a family of generators

Subtracting combinations of the prefix from the remaining columns is
a shear of determinant one. Orthogonality then makes the Gram matrix
block diagonal. The resulting determinant identity even permits a
dependent prefix.

Adapted from Yiming Gao and Honggang Hu, `RSA/Lattice/Completion.lean`
and `RSA/Lattice/QuotientDet.lean`, Apache-2.0. See `NOTICE.md`.
-/

@[expose] public section

namespace CVPBase
open scoped Matrix

variable {ι κ μ : Type*}

/-- Concatenating two generating families generates the sum of the two lattices. -/
theorem columnLattice_fromCols (B : Matrix ι κ ℚ) (D : Matrix ι μ ℚ) :
    columnLattice (B.fromCols D) = columnLattice B ⊔ columnLattice D := by
  apply le_antisymm
  · rw [columnLattice_le_iff]
    rintro (j | j)
    · exact (le_sup_left : columnLattice B ≤ columnLattice B ⊔ columnLattice D)
        (col_mem_columnLattice B j)
    · exact (le_sup_right : columnLattice D ≤ columnLattice B ⊔ columnLattice D)
        (col_mem_columnLattice D j)
  · exact sup_le
      (columnLattice_le_iff.mpr fun j => col_mem_columnLattice (B.fromCols D) (.inl j))
      (columnLattice_le_iff.mpr fun j => col_mem_columnLattice (B.fromCols D) (.inr j))

variable [Fintype ι]

/-- Project every column of `D` away from the rational span of the integer submodule `K`. -/
noncomputable def projectColumns (K : Submodule ℤ (ι → ℚ)) (D : Matrix ι μ ℚ) :
    Matrix ι μ ℚ := Matrix.of fun i j => projectAway (rationalSpan K) (D.col j) i

/-- Each column is the projection of the corresponding input column. -/
@[simp] theorem projectColumns_col (K : Submodule ℤ (ι → ℚ)) (D : Matrix ι μ ℚ) (j : μ) :
    (projectColumns K D).col j = projectAway (rationalSpan K) (D.col j) := rfl

/-- Projection commutes with taking the integer column span, including redundant generators. -/
theorem columnLattice_projectColumns (K : Submodule ℤ (ι → ℚ)) (D : Matrix ι μ ℚ) :
    columnLattice (projectColumns K D) = orthogonalQuotient (columnLattice D) K := by
  unfold orthogonalQuotient columnLattice
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

variable [Fintype κ]

/-- The familiar inverse-Gram formula for the intrinsic projection when the prefix
columns are independent. No inverse is used to define projection for dependent columns. -/
theorem projectAway_columnLattice [DecidableEq κ] {B : Matrix ι κ ℚ}
    (hb : LinearIndependent ℚ B.col) (x : ι → ℚ) :
    projectAway (rationalSpan (columnLattice B)) x =
      x - B.mulVec ((Bᵀ * B)⁻¹.mulVec (Bᵀ.mulVec x)) := by
  rw [projectAway_eq_iff]
  constructor
  · rw [sub_sub_cancel]
    exact mem_rationalSpan_columnLattice.mpr ⟨_, rfl⟩
  · have h : Bᵀ.mulVec (x - B.mulVec ((Bᵀ * B)⁻¹.mulVec (Bᵀ.mulVec x))) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec _ Bᵀ B, Matrix.mulVec_mulVec _ (Bᵀ * B),
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (gram_det_ne_zero_iff.mpr hb)),
        Matrix.one_mulVec, sub_self]
    apply mem_rationalOrthogonal_iff.mpr
    intro y hy
    obtain ⟨u, rfl⟩ := mem_rationalSpan_columnLattice.mp hy
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h, zero_dotProduct]

/-- A prefix and its projected suffix give a product formula for the Gram determinant.
The formula holds before imposing independence on either family. -/
theorem gram_det_fromCols [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    (B : Matrix ι κ ℚ) (D : Matrix ι μ ℚ) :
    ((B.fromCols D)ᵀ * B.fromCols D).det = (Bᵀ * B).det *
      ((projectColumns (columnLattice B) D)ᵀ * projectColumns (columnLattice B) D).det := by
  let Q := projectColumns (columnLattice B) D
  have residual (j : μ) : D.col j - Q.col j ∈ rationalSpan (columnLattice B) :=
    sub_projectAway_mem _ _
  choose c hc using fun j => mem_rationalSpan_columnLattice.mp (residual j)
  let C := Matrix.of fun i j => c j i
  have hD : B * C + Q = D := by
    apply Matrix.ext_col
    intro j
    exact (congrArg (· + Q.col j) (hc j)).trans (sub_add_cancel _ _)
  have orth : Qᵀ * B = 0 := by
    ext i j
    change Q.col i ⬝ᵥ B.col j = 0
    rw [dotProduct_comm]
    exact mem_rationalOrthogonal_iff.mp (projectAway_mem _ (D.col i)) _
      (mem_rationalSpan (col_mem_columnLattice B j))
  let U : Matrix (κ ⊕ μ) (κ ⊕ μ) ℚ := Matrix.fromBlocks 1 C 0 1
  have hU : U.det = 1 := by
    rw [show U = Matrix.fromBlocks 1 C 0 1 from rfl, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, Matrix.det_one, one_mul]
  have shear : B.fromCols Q * U = B.fromCols D := by
    rw [show U = Matrix.fromBlocks 1 C 0 1 from rfl, Matrix.fromCols_mul_fromBlocks,
      Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_one, hD]
  rw [← shear, gram_det_mul_right, hU, one_pow, mul_one, Matrix.transpose_fromCols,
    Matrix.fromRows_mul_fromCols, orth, Matrix.det_fromBlocks_zero₂₁]

omit [Fintype κ] in
/-- The projected suffix is independent exactly when the combined family is,
provided the prefix itself is independent. -/
theorem linearIndependent_fromCols_iff [Finite κ] [Finite μ] {B : Matrix ι κ ℚ}
    (hb : LinearIndependent ℚ B.col) (D : Matrix ι μ ℚ) :
    LinearIndependent ℚ (B.fromCols D).col ↔
      LinearIndependent ℚ (projectColumns (columnLattice B) D).col := by
  classical
  let := Fintype.ofFinite κ
  let := Fintype.ofFinite μ
  rw [← gram_det_ne_zero_iff, gram_det_fromCols, mul_ne_zero_iff,
    and_iff_right (gram_det_ne_zero_iff.mpr hb), gram_det_ne_zero_iff]

end CVPBase
