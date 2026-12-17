/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.ProjectedColumns

/-!
# Extending a given lattice basis

Lift a basis of the projected lattice one column at a time. Saturation
makes the difference between a lattice point and a lift of its projection
an integer combination of the specified prefix. Both the prescribed prefix
and the prescribed projected basis are preserved.

Adapted from Yiming Gao and Honggang Hu, `RSA/Lattice/Completion.lean`
and `RSA/Lattice/Quotient.lean`, Apache-2.0. See `NOTICE.md`.
-/

@[expose] public section

namespace CVPBase
open Module

variable {ι κ μ : Type*} {L : Submodule ℤ (ι → ℚ)} {B : Matrix ι κ ℚ} {D : Matrix ι μ ℚ}

/-- The columns of `D` complete the specified columns of `B` to a basis of `L`. -/
structure IsBasisExtension (L : Submodule ℤ (ι → ℚ)) (B : Matrix ι κ ℚ)
    (D : Matrix ι μ ℚ) : Prop where
  /-- The combined columns are independent in the original coordinates. -/
  independent : LinearIndependent ℚ (B.fromCols D).col
  /-- Their integer span is the ambient lattice. -/
  generates : columnLattice (B.fromCols D) = L

/-- The given prefix of a basis extension is itself independent. -/
theorem IsBasisExtension.prefix (h : IsBasisExtension L B D) : LinearIndependent ℚ B.col :=
  h.independent.comp Sum.inl Sum.inl_injective

/-- An extension exhibits the ambient lattice as a sum of two integer spans. -/
theorem IsBasisExtension.sup_eq (h : IsBasisExtension L B D) :
    columnLattice B ⊔ columnLattice D = L :=
  (columnLattice_fromCols B D).symm.trans h.generates

variable [Fintype ι]

/-- Projection of a lattice point uses the same integer coefficients in the projected family. -/
theorem projectAway_latticeMap [Fintype μ] (K : Submodule ℤ (ι → ℚ)) (D : Matrix ι μ ℚ)
    (z : μ → ℤ) :
    projectAway (rationalSpan K) (latticeMap D z) = latticeMap (projectColumns K D) z := by
  rw [latticeMap_eq_sum, latticeMap_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => map_zsmul _ _ _

/-- The projected suffix of any extension generates the entire orthogonal quotient. -/
theorem IsBasisExtension.projected_lattice (h : IsBasisExtension L B D) :
    columnLattice (projectColumns (columnLattice B) D) =
      orthogonalQuotient L (columnLattice B) := by
  have gone : orthogonalQuotient (columnLattice B) (columnLattice B) = ⊥ := by
    rw [orthogonalQuotient, eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot,
      LinearMap.ker_restrictScalars, ker_projectAway]
    exact fun _ hx => mem_rationalSpan hx
  rw [columnLattice_projectColumns, ← h.sup_eq, orthogonalQuotient, orthogonalQuotient,
    Submodule.map_sup, show (columnLattice B).map _ = ⊥ from gone, bot_sup_eq]

/-- The projected suffix is an independent presentation of the quotient. -/
theorem IsBasisExtension.projected_independent [Finite κ] [Finite μ] (h : IsBasisExtension L B D) :
    LinearIndependent ℚ (projectColumns (columnLattice B) D).col :=
  (linearIndependent_fromCols_iff h.prefix D).mp h.independent

omit [Fintype ι] in
/-- A prefix of an integer basis necessarily generates a saturated sublattice. -/
theorem IsBasisExtension.isSaturated [Finite ι] [Finite κ] [Finite μ] (h : IsBasisExtension L B D) :
    IsSaturated L (columnLattice B) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite μ
  have le : columnLattice B ≤ L := le_sup_left.trans_eq h.sup_eq
  apply (isSaturated_iff_eq_inf_ker (ker_projectAway (rationalSpan (columnLattice B)))).mpr
  apply le_antisymm
  · rw [ker_projectAway]
    exact le_inf le fun _ hx => mem_rationalSpan hx
  · rintro x ⟨hx, hk⟩
    rw [← h.sup_eq] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨z, rfl⟩ := mem_columnLattice.mp hv
    have zero : projectAway (rationalSpan (columnLattice B)) u = 0 := by
      rw [← LinearMap.mem_ker, ker_projectAway]
      exact mem_rationalSpan hu
    change projectAway _ (u + latticeMap D z) = 0 at hk
    rw [map_add, zero, zero_add, projectAway_latticeMap] at hk
    have hz := (injective_iff_map_eq_zero _).mp
      (latticeMap_injective_iff.mpr h.projected_independent) z hk
    rwa [hz, map_zero, add_zero]

/-- Any chosen basis of the quotient lifts to a completion of the given saturated prefix. -/
theorem exists_basisExtension_of_quotient_basis [Finite κ] [Finite μ]
    (hb : LinearIndependent ℚ B.col) (hs : IsSaturated L (columnLattice B))
    {Q : Matrix ι μ ℚ} (hq : LinearIndependent ℚ Q.col)
    (he : columnLattice Q = orthogonalQuotient L (columnLattice B)) :
    ∃ D : Matrix ι μ ℚ, IsBasisExtension L B D ∧ projectColumns (columnLattice B) D = Q := by
  choose v hv hp using fun j => mem_orthogonalQuotient.mp
    (show Q.col j ∈ orthogonalQuotient L (columnLattice B) by
      rw [← he]
      exact col_mem_columnLattice Q j)
  let D := Matrix.of fun i j => v j i
  have hD : columnLattice D ≤ L := columnLattice_le_iff.mpr hv
  have proj : projectColumns (columnLattice B) D = Q := Matrix.ext_col hp
  refine ⟨D, ⟨(linearIndependent_fromCols_iff hb D).mpr (proj.symm ▸ hq), ?_⟩, proj⟩
  rw [columnLattice_fromCols]
  apply le_antisymm (sup_le hs.le hD)
  intro x hx
  have im : projectAway (rationalSpan (columnLattice B)) x ∈ columnLattice Q :=
    he.symm ▸ mem_orthogonalQuotient.mpr ⟨x, hx, rfl⟩
  rw [← proj, columnLattice_projectColumns] at im
  obtain ⟨y, hy, heq⟩ := mem_orthogonalQuotient.mp im
  exact Submodule.mem_sup.mpr ⟨x - y, (hs.projectAway_eq_iff hx (hD hy)).mp heq.symm,
    y, hy, sub_add_cancel _ _⟩

omit [Fintype ι] in
/-- A saturated independent prefix extends to an integer basis of exact width. -/
theorem exists_basisExtension [Finite ι] [Fintype κ] [Submodule.IsLattice ℚ L]
    (hb : LinearIndependent ℚ B.col) (hs : IsSaturated L (columnLattice B)) :
    ∃ D : Matrix ι (Fin (finrank ℤ L - Fintype.card κ)) ℚ, IsBasisExtension L B D := by
  let := Fintype.ofFinite ι
  have rank := finrank_orthogonalQuotient_add hs.le
  rw [finrank_columnLattice_of_linearIndependent hb] at rank
  rw [← Nat.eq_sub_of_add_eq rank]
  obtain ⟨Q, hq, he⟩ := exists_matrix_basis (orthogonalQuotient L (columnLattice B))
  obtain ⟨D, hD, _⟩ := exists_basisExtension_of_quotient_basis hb hs hq he
  exact ⟨D, hD⟩

end CVPBase
