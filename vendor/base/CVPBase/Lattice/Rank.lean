/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.RationalSpan
public import Mathlib.Algebra.Module.Lattice.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank and independent presentations

For a finite family of rational columns, the integer rank of the lattice
equals the matrix rank. Linear independence is needed only to identify
that rank with the number of columns. All bases below may have width zero.

Adapted from Yiming Gao, `LinftySVP/Lattice/Shortest.lean`, and Yiming Gao
and Honggang Hu, `RSA/Lattice/Basic.lean`, `Rank.lean`, `Completion.lean`
and `Saturation.lean`, Apache-2.0.
See `NOTICE.md`.
-/

public section

namespace CVPBase

open Module

variable {ι κ μ : Type*}

/-- Finitely many columns present an algebraic lattice in its own rational span. -/
instance [Finite κ] (A : Matrix ι κ ℚ) : Submodule.IsLattice ℚ (columnLattice A) :=
  Submodule.IsLattice.of_fg ℚ (Submodule.fg_span (Set.finite_range A.col))

section Matrices

variable [Fintype κ] [Fintype μ] {A : Matrix ι κ ℚ} {B : Matrix ι μ ℚ}

/-- Integer coordinates are unique exactly when the rational columns are independent. -/
theorem latticeMap_injective_iff :
    Function.Injective (latticeMap A) ↔ LinearIndependent ℚ A.col := by
  rw [injective_iff_map_eq_zero, ← LinearIndependent.iff_fractionRing ℤ ℚ,
    Fintype.linearIndependent_iff]
  simp only [latticeMap_eq_sum, funext_iff, Pi.zero_apply]

/-- The dimension of the rational span is the matrix rank, even with redundant columns. -/
theorem finrank_rationalSpan_columnLattice (A : Matrix ι κ ℚ) :
    finrank ℚ (rationalSpan (columnLattice A)) = A.rank := by
  rw [rationalSpan_columnLattice, Matrix.rank_eq_finrank_span_cols]

/-- The integer rank of the lattice is the rational rank of any finite presentation. -/
theorem finrank_columnLattice (A : Matrix ι κ ℚ) :
    finrank ℤ (columnLattice A) = A.rank :=
  (Submodule.IsLattice.finrank_span_eq_finrank ℚ _).symm.trans
    (finrank_rationalSpan_columnLattice A)

/-- Equal column lattices have equal matrix ranks, even at different widths. -/
theorem rank_eq_of_columnLattice_eq (h : columnLattice A = columnLattice B) :
    A.rank = B.rank := by
  rw [← finrank_columnLattice, ← finrank_columnLattice, h]

/-- For independent generators the integer rank counts columns. -/
theorem finrank_columnLattice_of_linearIndependent (h : LinearIndependent ℚ A.col) :
    finrank ℤ (columnLattice A) = Fintype.card κ := by
  rw [finrank_columnLattice, Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card h]

/-- Any two independent presentations of the same lattice have the same width. -/
theorem card_eq_of_columnLattice_eq (hA : LinearIndependent ℚ A.col)
    (hB : LinearIndependent ℚ B.col) (h : columnLattice A = columnLattice B) :
    Fintype.card κ = Fintype.card μ := by
  rw [← finrank_columnLattice_of_linearIndependent hA,
    ← finrank_columnLattice_of_linearIndependent hB, h]

end Matrices

section Intersection

variable {E F : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]

/-- The rank of an intersection counts only the directions shared with the lattice span. -/
theorem finrank_inf_restrictScalars (L : Submodule ℤ E) [Submodule.IsLattice ℚ L]
    (W : Submodule ℚ E) :
    finrank ℤ (L ⊓ W.restrictScalars ℤ : Submodule ℤ E) =
      finrank ℚ (rationalSpan L ⊓ W : Submodule ℚ E) := by
  rw [← rationalSpan_inf_restrictScalars]
  exact (Submodule.IsLattice.finrank_span_eq_finrank ℚ _).symm

/-- Rank-nullity for the lattice points satisfying a system of rational linear equations.
The number of independent constraints is measured on the lattice span. -/
theorem finrank_map_add_finrank_inf_ker (L : Submodule ℤ E) [Submodule.IsLattice ℚ L]
    (f : E →ₗ[ℚ] F) :
    finrank ℚ ((rationalSpan L).map f) +
      finrank ℤ (L ⊓ f.ker.restrictScalars ℤ : Submodule ℤ E) = finrank ℤ L := by
  have : Module.Finite ℚ (rationalSpan L) :=
    Module.Finite.iff_fg.mpr (Submodule.IsLattice.fg ℚ L).span
  rw [finrank_inf_restrictScalars, ← Submodule.IsLattice.finrank_span_eq_finrank ℚ L,
    ← LinearMap.range_domRestrict, ← (f.ker.submoduleOfEquivInf (rationalSpan L)).finrank_eq]
  exact (f.domRestrict (rationalSpan L)).finrank_range_add_finrank_ker

end Intersection

/-- A finitely generated integer submodule in rational coordinates has an independent
matrix presentation with exactly its integer rank many columns. -/
theorem exists_matrix_basis (L : Submodule ℤ (ι → ℚ)) [Submodule.IsLattice ℚ L] :
    ∃ B : Matrix ι (Fin (finrank ℤ L)) ℚ, LinearIndependent ℚ B.col ∧ columnLattice B = L := by
  obtain ⟨b, hb⟩ := Submodule.IsLattice.exists_basis_linearIndependent ℚ L
  refine ⟨Matrix.of fun i j => (b j : ι → ℚ) i, hb, ?_⟩
  change Submodule.span ℤ (Set.range (L.subtype ∘ b)) = L
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, L.range_subtype]

/-- The intersection has an independent matrix basis in the original coordinates.
Its width is the dimension of the intersection of the two rational spaces. -/
theorem exists_inter_basis (L : Submodule ℤ (ι → ℚ)) [Submodule.IsLattice ℚ L]
    (W : Submodule ℚ (ι → ℚ)) :
    ∃ B : Matrix ι (Fin (finrank ℚ (rationalSpan L ⊓ W : Submodule ℚ (ι → ℚ)))) ℚ,
      LinearIndependent ℚ B.col ∧ columnLattice B = L ⊓ W.restrictScalars ℤ := by
  rw [← finrank_inf_restrictScalars]
  exact exists_matrix_basis _

end CVPBase
