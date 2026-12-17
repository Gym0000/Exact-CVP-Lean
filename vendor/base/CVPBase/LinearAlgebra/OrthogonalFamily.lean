/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.LinearAlgebra.Projection

/-!
# Projection along a finite orthogonal family

Zero entries contribute zero. This allows Gram–Schmidt to continue
after a dependent column without a separate rank computation.

The rational component formula follows Yiming Gao,
`LinftySVP/Preprocessing/RationalGS.lean`, Apache-2.0. See `NOTICE.md`.
-/

@[expose] public section

namespace CVPBase
open scoped Matrix

variable {ι κ : Type*} [Fintype ι]

/-- The component of `x` along `u`. A zero direction contributes the zero vector. -/
def dotComponent (u x : ι → ℚ) : ι → ℚ :=
  ((u ⬝ᵥ x) / (u ⬝ᵥ u)) • u

/-- Projection onto the span of a zero vector vanishes. -/
@[simp] theorem dotComponent_zero (x : ι → ℚ) : dotComponent 0 x = 0 := by
  simp [dotComponent]

/-- Subtract the components along the listed directions. -/
def orthogonalResidual (g : κ → ι → ℚ) (s : Finset κ) (x : ι → ℚ) : ι → ℚ :=
  x - ∑ i ∈ s, dotComponent (g i) x

/-- The sum formula for projection away from pairwise orthogonal directions.
No independence hypothesis is needed and the index set may be empty. -/
theorem projectAway_orthogonal_family (g : κ → ι → ℚ) (s : Finset κ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g i ⬝ᵥ g j = 0) (x : ι → ℚ) :
    projectAway (Submodule.span ℚ (g '' (s : Set κ))) x = orthogonalResidual g s x := by
  let p := ∑ j ∈ s, dotComponent (g j) x
  have pair (i : κ) (hi : i ∈ s) : g i ⬝ᵥ p = g i ⬝ᵥ x := by
    dsimp only [p]
    rw [dotProduct_sum, Finset.sum_eq_single_of_mem i hi]
    · by_cases hz : g i = 0
      · simp [hz]
      rw [dotComponent, dotProduct_smul, smul_eq_mul]
      exact div_mul_cancel₀ _ (mt dotProduct_self_eq_zero.mp hz)
    · intro j hj hji
      rw [dotComponent, dotProduct_smul, h i hi j hj hji.symm, smul_zero]
  change projectAway _ x = x - p
  rw [projectAway_eq_iff]
  constructor
  · rw [sub_sub_cancel]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · apply mem_rationalOrthogonal_iff.mpr
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      rw [dotProduct_sub, pair i hi, sub_self]
    | zero => exact zero_dotProduct _
    | add u v _ _ hu hv => rw [add_dotProduct, hu, hv, add_zero]
    | smul a u _ hu => rw [smul_dotProduct, hu, smul_zero]

end CVPBase
