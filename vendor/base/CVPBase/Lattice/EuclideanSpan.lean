/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.Determinant
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Data.Rat.BigOperators

/-!
# A rational lattice in its Euclidean span

A rank-deficient lattice is full in the real subspace it spans. We first
embed the rational points in Euclidean space and then restrict the ambient
space, retaining exactly the original points.

Adapted from Yiming Gao, `LinftySVP/Lattice/Basic.lean`, Apache-2.0.
See `NOTICE.md`.
-/

@[expose] public section

noncomputable section

namespace CVPBase
open Module
open scoped Matrix

variable {ι κ : Type*}

/-- Coordinatewise rational inclusion with the Euclidean norm on the target. -/
def euclideanEmbedding : (ι → ℚ) →ₗ[ℤ] EuclideanSpace ℝ ι where
  toFun x := WithLp.toLp 2 (fun i => (x i : ℝ))
  map_add' x y := by ext i; simp
  map_smul' a x := by ext i; simp

/-- Coordinates of the Euclidean embedding. -/
@[simp] theorem euclideanEmbedding_apply (x : ι → ℚ) (i : ι) :
    euclideanEmbedding x i = (x i : ℝ) := rfl

/-- The embedding retains the original rational coordinates. -/
theorem euclideanEmbedding_injective : Function.Injective (euclideanEmbedding (ι := ι)) := by
  intro x y h
  exact funext fun i => Rat.cast_injective (α := ℝ)
    (congrArg (fun v : EuclideanSpace ℝ ι => v i) h)

/-- The real span in the Euclidean ambient space. -/
def euclideanSpan (L : Submodule ℤ (ι → ℚ)) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  Submodule.span ℝ (L.map euclideanEmbedding : Set (EuclideanSpace ℝ ι))

/-- The same integer points, now viewed inside their real span. -/
def latticeInSpan (L : Submodule ℤ (ι → ℚ)) : Submodule ℤ (euclideanSpan L) :=
  (L.map euclideanEmbedding).comap ((euclideanSpan L).subtype.restrictScalars ℤ)

/-- Returning to ambient coordinates recovers exactly the image of the input lattice. -/
theorem map_latticeInSpan (L : Submodule ℤ (ι → ℚ)) :
    (latticeInSpan L).map ((euclideanSpan L).subtype.restrictScalars ℤ) =
      L.map euclideanEmbedding := by
  apply Submodule.map_comap_eq_of_le
  rw [LinearMap.range_restrictScalars, Submodule.range_subtype]
  exact fun _ hx => Submodule.subset_span hx

/-- The Euclidean Gram entries are casts of the original rational dot products. -/
theorem gram_euclideanEmbedding [Fintype ι] (A : Matrix ι κ ℚ) :
    Matrix.gram ℝ (euclideanEmbedding ∘ A.col) = (Aᵀ * A).map (fun q => (q : ℝ)) := by
  ext i j
  simp [Matrix.gram_apply, PiLp.inner_apply, Matrix.mul_apply, mul_comm]

/-- The embedded columns are independent over ℝ exactly when independent over ℚ. -/
theorem linearIndependent_euclideanEmbedding_iff [Finite ι] [Finite κ] (A : Matrix ι κ ℚ) :
    LinearIndependent ℝ (euclideanEmbedding ∘ A.col) ↔ LinearIndependent ℚ A.col := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [← Matrix.det_gram_ne_zero_iff_linearIndependent, gram_euclideanEmbedding,
    ← Rat.cast_det, Rat.cast_ne_zero, gram_det_ne_zero_iff]

/-- An independent presentation gives a real basis of the span whose integer
combinations are exactly the original lattice points in that span. -/
theorem exists_euclidean_basis [Finite ι] [Finite κ] {A : Matrix ι κ ℚ}
    (ha : LinearIndependent ℚ A.col) :
    ∃ b : Basis κ ℝ (euclideanSpan (columnLattice A)),
      (∀ j, (b j : EuclideanSpace ℝ ι) = euclideanEmbedding (A.col j)) ∧
      latticeInSpan (columnLattice A) = Submodule.span ℤ (Set.range b) := by
  let V := euclideanSpan (columnLattice A)
  let v : κ → V := fun j => ⟨euclideanEmbedding (A.col j),
    Submodule.subset_span ⟨_, col_mem_columnLattice A j, rfl⟩⟩
  have li : LinearIndependent ℝ v :=
    LinearIndependent.of_comp V.subtype ((linearIndependent_euclideanEmbedding_iff A).mpr ha)
  have image : (columnLattice A).map euclideanEmbedding =
      Submodule.span ℤ (Set.range (euclideanEmbedding ∘ A.col)) := by
    rw [columnLattice, Submodule.map_span, Set.range_comp]
  have full : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply Submodule.map_injective_of_injective V.injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top]
    change Submodule.span ℝ (Set.range (euclideanEmbedding ∘ A.col)) =
      euclideanSpan (columnLattice A)
    rw [euclideanSpan, image, Submodule.span_span_of_tower]
  refine ⟨Basis.mk li full.ge, ?_, ?_⟩
  · intro j
    rw [Basis.mk_apply]
  · rw [Basis.coe_mk]
    apply Submodule.map_injective_of_injective
      (f := V.subtype.restrictScalars ℤ) V.injective_subtype
    rw [map_latticeInSpan, Submodule.map_span, ← Set.range_comp]
    exact image

/-- Every finitely generated rational lattice has a real basis of its own span
whose integer span is the embedded lattice. -/
theorem exists_basis_latticeInSpan [Finite ι] (L : Submodule ℤ (ι → ℚ)) [Submodule.IsLattice ℚ L] :
    ∃ b : Basis (Fin (finrank ℤ L)) ℝ (euclideanSpan L),
      latticeInSpan L = Submodule.span ℤ (Set.range b) := by
  obtain ⟨A, ha, he⟩ := exists_matrix_basis L
  obtain ⟨b, _, hb⟩ := exists_euclidean_basis ha
  have h : ∃ c : Basis (Fin (finrank ℤ L)) ℝ (euclideanSpan (columnLattice A)),
      latticeInSpan (columnLattice A) = Submodule.span ℤ (Set.range c) := ⟨b, hb⟩
  rwa [he] at h

instance [Finite ι] (L : Submodule ℤ (ι → ℚ)) [Submodule.IsLattice ℚ L] :
    DiscreteTopology (latticeInSpan L) := by
  let := Fintype.ofFinite ι
  obtain ⟨b, hb⟩ := exists_basis_latticeInSpan L
  rw [hb]
  infer_instance

instance [Fintype ι] (L : Submodule ℤ (ι → ℚ)) [Submodule.IsLattice ℚ L] :
    IsZLattice ℝ (latticeInSpan L) := by
  constructor
  obtain ⟨b, hb⟩ := exists_basis_latticeInSpan L
  rw [hb]
  exact ZSpan.span_top b

/-- The real dimension of the Euclidean span is the integer lattice rank. -/
theorem finrank_euclideanSpan [Finite ι] (L : Submodule ℤ (ι → ℚ)) [Submodule.IsLattice ℚ L] :
    finrank ℝ (euclideanSpan L) = finrank ℤ L := by
  obtain ⟨b, _⟩ := exists_basis_latticeInSpan L
  rw [finrank_eq_card_basis b, Fintype.card_fin]

end CVPBase
