/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.Rank
public import CVPBase.Lattice.Saturation
public import CVPBase.LinearAlgebra.Projection

/-!
# Orthogonal quotients of rational lattices

The image under projection is a lattice in the original ambient coordinates.
The kernel on the ambient lattice is the saturation of the sublattice.
For a saturated sublattice this realizes the algebraic quotient isomorphically.

Adapted from Yiming Gao and Honggang Hu, `RSA/Lattice/Quotient.lean`
and `Saturation.lean`, Apache-2.0. See `NOTICE.md`.
-/

@[expose] public section
noncomputable section

namespace CVPBase
open Module

variable {ι : Type*} [Fintype ι] {L K : Submodule ℤ (ι → ℚ)}

/-- Project the points of `L` away from the rational span of `K`. -/
def orthogonalQuotient (L K : Submodule ℤ (ι → ℚ)) : Submodule ℤ (ι → ℚ) :=
  L.map ((projectAway (rationalSpan K)).restrictScalars ℤ)

/-- A quotient point has an actual integer-lattice preimage. -/
theorem mem_orthogonalQuotient {x : ι → ℚ} :
    x ∈ orthogonalQuotient L K ↔ ∃ y ∈ L, projectAway (rationalSpan K) y = x := Iff.rfl

instance (L K : Submodule ℤ (ι → ℚ)) [Submodule.IsLattice ℚ L] :
    Submodule.IsLattice ℚ (orthogonalQuotient L K) :=
  Submodule.IsLattice.of_fg ℚ ((Submodule.IsLattice.fg ℚ L).map _)

/-- The kernel on lattice points includes all integer divisions that remain in `L`. -/
theorem projectAway_eq_zero_iff_mem_saturationIn {x : ι → ℚ} (hx : x ∈ L) :
    projectAway (rationalSpan K) x = 0 ↔ x ∈ saturationIn L K := by
  rw [← LinearMap.mem_ker, ker_projectAway]
  exact ⟨fun h => ⟨hx, h⟩, And.right⟩

/-- Projected points in the ambient lattice coincide exactly modulo a saturated sublattice. -/
theorem IsSaturated.projectAway_eq_iff (h : IsSaturated L K) {x y : ι → ℚ}
    (hx : x ∈ L) (hy : y ∈ L) :
    projectAway (rationalSpan K) x = projectAway (rationalSpan K) y ↔ x - y ∈ K :=
  h.map_eq_iff_sub_mem (ker_projectAway _) hx hy

/-- Saturation leaves the projected lattice unchanged. -/
theorem orthogonalQuotient_saturationIn (h : K ≤ L) :
    orthogonalQuotient L (saturationIn L K) = orthogonalQuotient L K := by
  rw [orthogonalQuotient, rationalSpan_saturationIn h]
  rfl

/-- Projection as a surjection between the actual integer modules. -/
def projectLattice (L K : Submodule ℤ (ι → ℚ)) : L →ₗ[ℤ] orthogonalQuotient L K :=
  ((projectAway (rationalSpan K)).restrictScalars ℤ).submoduleMap L

/-- Every projected point is attained by projection on the integer module. -/
theorem projectLattice_surjective (L K : Submodule ℤ (ι → ℚ)) :
    Function.Surjective (projectLattice L K) :=
  LinearMap.submoduleMap_surjective _ _

/-- For a saturated sublattice, projection on the integer module has precisely that kernel. -/
theorem IsSaturated.ker_projectLattice (h : IsSaturated L K) :
    (projectLattice L K).ker = K.submoduleOf L := by
  ext x
  rw [LinearMap.mem_ker, Subtype.ext_iff]
  change projectAway (rationalSpan K) x = 0 ↔ (x : ι → ℚ) ∈ K
  simpa only [map_zero, sub_zero] using h.projectAway_eq_iff x.property L.zero_mem

/-- The algebraic quotient by a saturated sublattice is the projected lattice. -/
def IsSaturated.quotientEquiv (h : IsSaturated L K) :
    (L ⧸ K.submoduleOf L) ≃ₗ[ℤ] orthogonalQuotient L K :=
  (Submodule.quotEquivOfEq _ _ h.ker_projectLattice.symm).trans
    ((projectLattice L K).quotKerEquivOfSurjective (projectLattice_surjective L K))

/-- On a representative the quotient isomorphism is the original rational projection. -/
@[simp] theorem IsSaturated.quotientEquiv_mk (h : IsSaturated L K) (x : L) :
    (h.quotientEquiv (Submodule.Quotient.mk x) : ι → ℚ) = projectAway (rationalSpan K) x := by
  rw [quotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

/-- The rank of the projected lattice plus that of the sublattice is the original rank.
The dimension statement does not require saturation. -/
theorem finrank_orthogonalQuotient_add [Submodule.IsLattice ℚ L] [Submodule.IsLattice ℚ K]
    (h : K ≤ L) :
    finrank ℤ (orthogonalQuotient L K) + finrank ℤ K = finrank ℤ L := by
  have hr := finrank_map_add_finrank_inf_ker L (projectAway (rationalSpan K))
  rw [ker_projectAway, finrank_inf_restrictScalars, inf_of_le_right (rationalSpan_mono h),
    ← rationalSpan_map] at hr
  rw [← Submodule.IsLattice.finrank_span_eq_finrank ℚ (orthogonalQuotient L K),
    ← Submodule.IsLattice.finrank_span_eq_finrank ℚ K]
  exact hr

/-- Projected lattice points are perpendicular to the entire prefix span. -/
theorem orthogonalQuotient_le (L K : Submodule ℤ (ι → ℚ)) :
    orthogonalQuotient L K ≤ (rationalOrthogonal (rationalSpan K)).restrictScalars ℤ := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := mem_orthogonalQuotient.mp hx
  exact projectAway_mem _ _

/-- Successive quotient lattices along a flag have exactly the same ambient points as
direct projection. Neither saturation nor strict inclusion is needed. -/
theorem orthogonalQuotient_orthogonalQuotient (L : Submodule ℤ (ι → ℚ))
    {N : Submodule ℤ (ι → ℚ)} (h : K ≤ N) :
    orthogonalQuotient (orthogonalQuotient L K) (orthogonalQuotient N K) =
      orthogonalQuotient L N := by
  unfold orthogonalQuotient
  rw [rationalSpan_map, ← Submodule.map_comp]
  apply congrArg (fun f : (ι → ℚ) →ₗ[ℤ] (ι → ℚ) => L.map f)
  exact LinearMap.ext (projectAway_map_projectAway (rationalSpan_mono h))

/-- A saturated intermediate lattice stays saturated after projecting along a sublattice. -/
theorem IsSaturated.project {N : Submodule ℤ (ι → ℚ)} (hs : IsSaturated L N) (h : K ≤ N) :
    IsSaturated (orthogonalQuotient L K) (orthogonalQuotient N K) := by
  apply isSaturated_iff_eq_inf_rationalSpan.mpr
  apply le_antisymm
  · exact le_inf (Submodule.map_mono hs.le) fun _ hx => mem_rationalSpan hx
  · rintro x ⟨hx, hw⟩
    obtain ⟨y, hy, rfl⟩ := mem_orthogonalQuotient.mp hx
    have hin : projectAway (rationalSpan K) y ∈ rationalSpan N := by
      rw [orthogonalQuotient, rationalSpan_map, map_projectAway_eq_inf (rationalSpan_mono h)] at hw
      exact hw.1
    refine mem_orthogonalQuotient.mpr ⟨y, ?_, rfl⟩
    rw [hs.eq_inf_rationalSpan]
    refine ⟨hy, ?_⟩
    change y ∈ rationalSpan N
    simpa only [sub_add_cancel] using
      (rationalSpan N).add_mem (rationalSpan_mono h (sub_projectAway_mem _ y)) hin

end CVPBase
