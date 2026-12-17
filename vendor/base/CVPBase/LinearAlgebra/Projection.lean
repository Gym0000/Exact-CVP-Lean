/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection

/-!
# Orthogonal projection in rational coordinates

Use the dot product as a bilinear form. This gives a rational linear
projection without choosing a basis of the subspace being removed.
-/

@[expose] public section

namespace CVPBase
open scoped Matrix

variable {ι : Type*} [Fintype ι]

/-- The orthogonal complement for the ordinary rational dot product. -/
def rationalOrthogonal (W : Submodule ℚ (ι → ℚ)) : Submodule ℚ (ι → ℚ) :=
  LinearMap.BilinForm.orthogonal (dotProductBilin ℚ ℚ) W

/-- Membership in the orthogonal complement amounts to a family of dot product equations. -/
theorem mem_rationalOrthogonal_iff {W : Submodule ℚ (ι → ℚ)} {y : ι → ℚ} :
    y ∈ rationalOrthogonal W ↔ ∀ x ∈ W, x ⬝ᵥ y = 0 :=
  LinearMap.BilinForm.mem_orthogonal_iff

/-- Positive definiteness makes the rational orthogonal complement a direct complement. -/
theorem isCompl_rationalOrthogonal (W : Submodule ℚ (ι → ℚ)) :
    IsCompl W (rationalOrthogonal W) := by
  let b : LinearMap.BilinForm ℚ (ι → ℚ) := dotProductBilin ℚ ℚ
  have symm : b.IsSymm := ⟨dotProduct_comm⟩
  apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint symm.isRefl).mpr
  exact Submodule.disjoint_def.mpr fun x hx hy =>
    dotProduct_self_eq_zero.mp (mem_rationalOrthogonal_iff.mp hy x hx)

/-- Project onto the orthogonal complement of `W`, retaining the ambient coordinates. -/
noncomputable def projectAway (W : Submodule ℚ (ι → ℚ)) : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) :=
  (rationalOrthogonal W).projection W (isCompl_rationalOrthogonal W).symm

variable (W : Submodule ℚ (ι → ℚ))

/-- Precisely the directions in `W` disappear. -/
@[simp] theorem ker_projectAway : (projectAway W).ker = W :=
  Submodule.ker_projection _

/-- Projection preserves every vector in the orthogonal complement. -/
theorem projectAway_eq_self_iff (x : ι → ℚ) :
    projectAway W x = x ↔ x ∈ rationalOrthogonal W :=
  Submodule.projection_eq_self_iff _ x

/-- The removed component is a vector of the prescribed rational subspace. -/
theorem sub_projectAway_mem (x : ι → ℚ) : x - projectAway W x ∈ W :=
  Submodule.sub_projection_mem _ x

/-- Each projected vector is perpendicular to the whole subspace. -/
theorem projectAway_mem (x : ι → ℚ) : projectAway W x ∈ rationalOrthogonal W :=
  Submodule.projection_apply_mem _ x

/-- Applying the projection twice has the same effect as applying it once. -/
@[simp] theorem projectAway_projectAway (x : ι → ℚ) :
    projectAway W (projectAway W x) = projectAway W x :=
  (projectAway_eq_self_iff W _).mpr (projectAway_mem W x)

/-- Orthogonality and the removed component determine the projection uniquely. -/
theorem projectAway_eq_iff {x y : ι → ℚ} :
    projectAway W x = y ↔ x - y ∈ W ∧ y ∈ rationalOrthogonal W := by
  constructor
  · rintro rfl
    exact ⟨sub_projectAway_mem W x, projectAway_mem W x⟩
  · rintro ⟨hx, hy⟩
    rw [← ker_projectAway W, LinearMap.mem_ker, map_sub, sub_eq_zero] at hx
    exact hx.trans ((projectAway_eq_self_iff W y).mpr hy)

/-- Pythagoras in exact rational arithmetic. -/
theorem dotProduct_projectAway_add (x : ι → ℚ) :
    projectAway W x ⬝ᵥ projectAway W x +
      (x - projectAway W x) ⬝ᵥ (x - projectAway W x) = x ⬝ᵥ x := by
  have h := mem_rationalOrthogonal_iff.mp (projectAway_mem W x) _ (sub_projectAway_mem W x)
  rw [sub_dotProduct, sub_eq_zero] at h
  rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm (projectAway W x) x,
    h, sub_self, sub_zero, add_sub_cancel]

variable {U V : Submodule ℚ (ι → ℚ)}

/-- Within a larger subspace, the image of projection is the orthogonal slice. -/
theorem map_projectAway_eq_inf (h : U ≤ V) :
    V.map (projectAway U) = V ⊓ rationalOrthogonal U := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, projectAway_mem U x⟩
    change projectAway U x ∈ V
    simpa only [sub_sub_cancel] using V.sub_mem hx (h (sub_projectAway_mem U x))
  · exact fun x hx => ⟨x, hx.1, (projectAway_eq_self_iff U x).mpr hx.2⟩

/-- Successive projection along nested subspaces agrees pointwise with direct projection. -/
theorem projectAway_map_projectAway (h : U ≤ V) (x : ι → ℚ) :
    projectAway (V.map (projectAway U)) (projectAway U x) = projectAway V x := by
  have hv := mem_rationalOrthogonal_iff.mp (projectAway_mem V x)
  have fixed : projectAway U (projectAway V x) = projectAway V x := by
    rw [projectAway_eq_self_iff, mem_rationalOrthogonal_iff]
    exact fun z hz => hv z (h hz)
  rw [projectAway_eq_iff]
  constructor
  · refine ⟨x - projectAway V x, sub_projectAway_mem V x, ?_⟩
    rw [map_sub, fixed]
  · rw [map_projectAway_eq_inf h, mem_rationalOrthogonal_iff]
    exact fun z hz => hv z hz.1

end CVPBase
