/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.RationalSpan
public import Mathlib.GroupTheory.Subgroup.Saturated

/-!
# Saturated sublattices

Saturation is relative to an ambient integer submodule. In a rational
vector space the saturated submodules of a fixed lattice are precisely
its intersections with rational subspaces.

Adapted from Yiming Gao and Honggang Hu, `RSA/Lattice/Saturation.lean`
(§3), Apache-2.0. See `NOTICE.md`.
-/

@[expose] public section

namespace CVPBase

variable {E : Type*} [AddCommGroup E] {L K N : Submodule ℤ E}

/-- `IsSaturated L K` means that `K` is a saturated submodule of `L`.
Both submodules are given in the same ambient coordinates. -/
structure IsSaturated (L K : Submodule ℤ E) : Prop where
  /-- The submodule is contained in the specified ambient lattice. -/
  le : K ≤ L
  /-- Division by a nonzero integer stays in `K` whenever the result belongs to `L`. -/
  mem_of_zsmul_mem : ∀ {a : ℤ} {x : E}, a ≠ 0 → x ∈ L → a • x ∈ K → x ∈ K

/-- Mathlib's saturation predicate on the subgroup inside `L` gives the same
condition once inclusion in the ambient lattice has been checked. -/
theorem isSaturated_iff_nsmulSaturated :
    IsSaturated L K ↔ K ≤ L ∧ (K.submoduleOf L).toAddSubgroup.NSMulSaturated := by
  rw [AddSubgroup.saturated_iff_zsmul]
  constructor
  · intro h
    refine ⟨h.le, fun a x hx => or_iff_not_imp_left.mpr fun ha => ?_⟩
    exact h.mem_of_zsmul_mem ha x.property hx
  · rintro ⟨hle, hs⟩
    exact ⟨hle, fun {a x} ha hx h => (hs a ⟨x, hx⟩ h).resolve_left ha⟩

variable [Module ℚ E]

/-- Cutting an integer submodule by any rational subspace gives a saturated submodule. -/
theorem isSaturated_inf_restrictScalars (L : Submodule ℤ E) (W : Submodule ℚ E) :
    IsSaturated L (L ⊓ W.restrictScalars ℤ) :=
  ⟨inf_le_left, fun {_ _} ha hx hax => ⟨hx, (zsmul_mem_subspace_iff W ha).mp hax.2⟩⟩

/-- A saturated submodule contains exactly the ambient points in its rational span. -/
theorem IsSaturated.eq_inf_rationalSpan (h : IsSaturated L K) :
    K = L ⊓ (rationalSpan K).restrictScalars ℤ := by
  apply le_antisymm
  · exact le_inf h.le fun _ hx => mem_rationalSpan hx
  · rintro x ⟨hx, hspan⟩
    obtain ⟨a, ha, hax⟩ := mem_rationalSpan_iff.mp hspan
    exact h.mem_of_zsmul_mem ha hx hax

/-- Saturation is equivalent to recovering the submodule by intersection. -/
theorem isSaturated_iff_eq_inf_rationalSpan :
    IsSaturated L K ↔ K = L ⊓ (rationalSpan K).restrictScalars ℤ := by
  refine ⟨IsSaturated.eq_inf_rationalSpan, fun h => ?_⟩
  rw [h]
  exact isSaturated_inf_restrictScalars _ _

/-- Within a fixed ambient lattice a saturated sublattice is determined by its span. -/
theorem IsSaturated.eq_of_rationalSpan_eq (hK : IsSaturated L K) (hN : IsSaturated L N)
    (h : rationalSpan K = rationalSpan N) : K = N := by
  rw [hK.eq_inf_rationalSpan, hN.eq_inf_rationalSpan, h]

/-- The points of the ambient lattice in the rational span of `K`.
For `K ≤ L` this is the saturation of `K` in `L`. -/
abbrev saturationIn (L K : Submodule ℤ E) : Submodule ℤ E :=
  L ⊓ (rationalSpan K).restrictScalars ℤ

/-- Saturating a sublattice preserves its rational span. -/
theorem rationalSpan_saturationIn (h : K ≤ L) :
    rationalSpan (saturationIn L K) = rationalSpan K := by
  rw [saturationIn, rationalSpan_inf_restrictScalars, inf_of_le_right (rationalSpan_mono h)]

variable {F : Type*} [AddCommGroup F] [Module ℚ F] {f : E →ₗ[ℚ] F}

/-- A linear map with kernel the span of `K` cuts out `K` inside `L` exactly
when `K` is saturated in `L`. -/
theorem isSaturated_iff_eq_inf_ker (hf : f.ker = rationalSpan K) :
    IsSaturated L K ↔ K = L ⊓ f.ker.restrictScalars ℤ := by
  rw [hf, isSaturated_iff_eq_inf_rationalSpan]

/-- On the ambient lattice the fibers are precisely the cosets of a saturated kernel. -/
theorem IsSaturated.map_eq_iff_sub_mem (h : IsSaturated L K) (hf : f.ker = rationalSpan K)
    {x y : E} (hx : x ∈ L) (hy : y ∈ L) : f x = f y ↔ x - y ∈ K := by
  rw [(isSaturated_iff_eq_inf_ker hf).mp h, Submodule.mem_inf, Submodule.restrictScalars_mem,
    LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact ⟨fun he => ⟨L.sub_mem hx hy, he⟩, And.right⟩

end CVPBase
