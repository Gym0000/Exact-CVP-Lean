/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.Rank
public import CVPBase.LinearAlgebra.Gram

/-!
# Change of basis and the rational squared covolume

The determinant of the Gram matrix of an independent integer basis is
an invariant of the lattice. Working over ℚ keeps this invariant exact.
No topology or choice of real coordinates is needed here.

The matrix criterion for inclusion comes from the sources in `Lattice.Basic`.
Adapted from Yiming Gao and Honggang Hu, `RSA/LinAlg/LatDet.lean`,
Apache-2.0; see `NOTICE.md`.
-/

@[expose] public section

namespace CVPBase
open scoped Matrix

variable {ι κ μ : Type*}

/-- Permuting or relabelling generators does not change their integer span. -/
theorem columnLattice_reindex (A : Matrix ι κ ℚ) (e : μ ≃ κ) :
    columnLattice (A.submatrix id e) = columnLattice A := by
  change Submodule.span ℤ (Set.range (A.col ∘ e)) = columnLattice A
  rw [e.surjective.range_comp]
  rfl

section Change
variable [Fintype κ] [DecidableEq κ] {A B : Matrix ι κ ℚ}

/-- A unimodular change of generators preserves the lattice even for dependent columns. -/
theorem columnLattice_mul_unimodular (A : Matrix ι κ ℚ) {U : Matrix κ κ ℤ}
    (hu : |U.det| = 1) :
    columnLattice (A * U.map (Int.castRingHom ℚ)) = columnLattice A := by
  have unit : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr (Int.isUnit_iff_abs_eq.mpr hu)
  obtain ⟨V, hv⟩ := isUnit_iff_exists_inv.mp unit
  refine le_antisymm ((columnLattice_le_iff_exists_matrix _ _).mpr ⟨U, rfl⟩)
    ((columnLattice_le_iff_exists_matrix _ _).mpr ⟨V, ?_⟩)
  rw [Matrix.mul_assoc, ← Matrix.map_mul, hv, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.mul_one]

/-- An independent presentation and any presentation of the same width generate
the same lattice exactly when they differ by an integral unimodular matrix. -/
theorem columnLattice_eq_iff_unimodular (ha : LinearIndependent ℚ A.col) :
    columnLattice B = columnLattice A ↔
      ∃ U : Matrix κ κ ℤ, |U.det| = 1 ∧ B = A * U.map (Int.castRingHom ℚ) := by
  constructor
  · intro h
    obtain ⟨U, hu⟩ := (columnLattice_le_iff_exists_matrix A B).mp h.le
    obtain ⟨V, hv⟩ := (columnLattice_le_iff_exists_matrix B A).mp h.ge
    have hinv : U * V = 1 := by
      apply Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective
      dsimp only
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
      apply Matrix.ext_col
      intro j
      apply Matrix.mulVec_injective_iff.mpr ha
      change (A * (U.map (Int.castRingHom ℚ) * V.map (Int.castRingHom ℚ))).col j =
        (A * (1 : Matrix κ κ ℚ)).col j
      rw [← Matrix.mul_assoc, ← hu, ← hv, Matrix.mul_one]
    have det : U.det * V.det = 1 := by rw [← Matrix.det_mul, hinv, Matrix.det_one]
    exact ⟨U, Int.isUnit_iff_abs_eq.mp (IsUnit.of_mul_eq_one _ det), hu⟩
  · rintro ⟨U, hu, rfl⟩
    exact columnLattice_mul_unimodular _ hu

end Change

variable [Fintype ι]

/-- The Gram determinant agrees for any two independent presentations,
including presentations with different column index types. -/
theorem gram_det_eq_of_columnLattice_eq [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    {A : Matrix ι κ ℚ} {B : Matrix ι μ ℚ} (ha : LinearIndependent ℚ A.col)
    (hb : LinearIndependent ℚ B.col) (h : columnLattice A = columnLattice B) :
    (Aᵀ * A).det = (Bᵀ * B).det := by
  let e := Fintype.equivOfCardEq (card_eq_of_columnLattice_eq ha hb h)
  obtain ⟨U, hu, he⟩ := (columnLattice_eq_iff_unimodular ha).mp
    ((columnLattice_reindex B e).trans h.symm)
  have hd : (U.map (Int.castRingHom ℚ)).det = (U.det : ℚ) :=
    ((Int.castRingHom ℚ).map_det U).symm
  rw [← gram_det_reindex B e, he, gram_det_mul_right, hd]
  rcases Int.isUnit_iff.mp (Int.isUnit_iff_abs_eq.mpr hu) with h | h <;> simp [h]

/-- The squared covolume in the Euclidean span, as a rational number.
Use `covolumeSq_columnLattice` to evaluate it on any independent presentation. -/
noncomputable def covolumeSq (L : Submodule ℤ (ι → ℚ)) [Submodule.IsLattice ℚ L] : ℚ :=
  let B := (exists_matrix_basis L).choose
  (Bᵀ * B).det

/-- An independent generating family computes the intrinsic squared covolume. -/
theorem covolumeSq_columnLattice [Fintype κ] [DecidableEq κ] {A : Matrix ι κ ℚ}
    (ha : LinearIndependent ℚ A.col) :
    covolumeSq (columnLattice A) = (Aᵀ * A).det := by
  have h := (exists_matrix_basis (columnLattice A)).choose_spec
  exact gram_det_eq_of_columnLattice_eq h.1 ha h.2

/-- Squared covolume is positive at every rank. -/
theorem covolumeSq_pos (L : Submodule ℤ (ι → ℚ)) [Submodule.IsLattice ℚ L] :
    0 < covolumeSq L :=
  gram_det_pos_iff.mpr (exists_matrix_basis L).choose_spec.1

/-- The empty basis gives squared covolume one. -/
theorem covolumeSq_eq_one_of_eq_bot (L : Submodule ℤ (ι → ℚ)) [Submodule.IsLattice ℚ L]
    (h : L = ⊥) : covolumeSq L = 1 := by
  have hz : Module.finrank ℤ L = 0 := by rw [h, finrank_bot]
  have : IsEmpty (Fin (Module.finrank ℤ L)) := by rw [hz]; infer_instance
  exact Matrix.det_isEmpty

/-- Squaring a determinant computes squared covolume for a nonsingular square matrix. -/
theorem covolumeSq_of_det_ne_zero [DecidableEq ι] {A : Matrix ι ι ℚ} (ha : A.det ≠ 0) :
    covolumeSq (columnLattice A) = A.det ^ 2 := by
  rw [covolumeSq_columnLattice (Matrix.mulVec_injective_iff.mp
    (Matrix.mulVec_injective_of_det_ne_zero ha)), Matrix.det_mul, Matrix.det_transpose, pow_two]

end CVPBase
