/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.Determinant
public import CVPBase.LinearAlgebra.Hadamard
import Mathlib.Data.Rat.BigOperators

/-!
# Intrinsic covolume and determinant bounds

A rational Gram determinant specifies the square of covolume only for
an independent generating family. For the measure-theoretic interpretation,
see `CVPBase.Lattice.EuclideanVolume`.

Adapted from Yiming Gao and Honggang Hu, `RSA/LinAlg/LatDet.lean` and
`RSA/LinAlg/Hadamard.lean`, and Yiming Gao, `LinftySVP/Lattice/Basic.lean`,
Apache-2.0. See `NOTICE.md`.
-/

@[expose] public section

namespace CVPBase
open scoped Matrix

variable {ι κ : Type*} [Fintype ι]

/-- The Euclidean covolume of a rational lattice in its own real span. -/
noncomputable def covolume (L : Submodule ℤ (ι → ℚ)) [Submodule.IsLattice ℚ L] : ℝ :=
  Real.sqrt (covolumeSq L : ℝ)

/-- Covolume is strictly positive, even for the zero lattice. -/
theorem covolume_pos (L : Submodule ℤ (ι → ℚ)) [Submodule.IsLattice ℚ L] :
    0 < covolume L :=
  Real.sqrt_pos.mpr (Rat.cast_pos.mpr (covolumeSq_pos L))

/-- Squaring recovers the exact rational invariant. -/
theorem covolume_sq (L : Submodule ℤ (ι → ℚ)) [Submodule.IsLattice ℚ L] :
    covolume L ^ 2 = (covolumeSq L : ℝ) :=
  Real.sq_sqrt (Rat.cast_nonneg.mpr (covolumeSq_pos L).le)

/-- The covolume in dimension zero is one. -/
theorem covolume_eq_one_of_eq_bot (L : Submodule ℤ (ι → ℚ)) [Submodule.IsLattice ℚ L]
    (h : L = ⊥) : covolume L = 1 := by
  rw [covolume, covolumeSq_eq_one_of_eq_bot L h, Rat.cast_one, Real.sqrt_one]

/-- In the nonsingular square case this is the usual absolute determinant. -/
theorem covolume_eq_abs_det [DecidableEq ι] {A : Matrix ι ι ℚ} (ha : A.det ≠ 0) :
    covolume (columnLattice A) = |(A.det : ℝ)| := by
  rw [covolume, covolumeSq_of_det_ne_zero ha, Rat.cast_pow, Real.sqrt_sq_eq_abs]

section Presentation
variable [Fintype κ] [DecidableEq κ] {A : Matrix ι κ ℚ}

/-- An independent basis presents covolume by the square root of its Gram determinant. -/
theorem covolume_columnLattice (ha : LinearIndependent ℚ A.col) :
    covolume (columnLattice A) = Real.sqrt ((Aᵀ * A).det : ℝ) := by
  rw [covolume, covolumeSq_columnLattice ha]

/-- Precisely the independent presentations give the intrinsic squared covolume directly. -/
theorem gram_det_eq_covolumeSq_iff (A : Matrix ι κ ℚ) :
    (Aᵀ * A).det = covolumeSq (columnLattice A) ↔ LinearIndependent ℚ A.col := by
  refine ⟨fun h => gram_det_pos_iff.mp ?_, fun ha => (covolumeSq_columnLattice ha).symm⟩
  rw [h]
  exact covolumeSq_pos _

/-- Even with redundant generators the full-column Gram determinant gives a lower bound. -/
theorem gram_det_le_covolumeSq (A : Matrix ι κ ℚ) :
    (Aᵀ * A).det ≤ covolumeSq (columnLattice A) := by
  by_cases ha : LinearIndependent ℚ A.col
  · exact (covolumeSq_columnLattice ha).ge
  · rw [not_ne_iff.mp (mt gram_det_ne_zero_iff.mp ha)]
    exact (covolumeSq_pos _).le

omit [DecidableEq κ] in
/-- Hadamard's upper bound for an independent integer basis in rational coordinates. -/
theorem covolume_le_prod (ha : LinearIndependent ℚ A.col) :
    covolume (columnLattice A) ≤ ∏ j, Real.sqrt (∑ i, (A i j : ℝ) ^ 2) := by
  classical
  rw [covolume_columnLattice ha, ← Real.sqrt_prod (x := fun j => ∑ i, (A i j : ℝ) ^ 2)
    Finset.univ (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [Rat.cast_det]
  change ((Aᵀ * A).map (algebraMap ℚ ℝ)).det ≤ _
  rw [Matrix.map_mul, Matrix.transpose_map]
  exact gram_det_le_prod _

end Presentation

/-- Any full-column minor gives a lower bound, also for a redundant presentation. -/
theorem abs_minor_det_le_covolume [LinearOrder ι] {n : ℕ} (A : Matrix ι (Fin n) ℚ)
    (s : Fin n ↪o ι) : |((A.submatrix s id).det : ℝ)| ≤ covolume (columnLattice A) := by
  rw [← Real.sqrt_sq_eq_abs, covolume]
  apply Real.sqrt_le_sqrt
  rw [← Rat.cast_pow]
  exact Rat.cast_le.mpr ((minor_det_sq_le_gram_det A s).trans (gram_det_le_covolumeSq A))

end CVPBase
