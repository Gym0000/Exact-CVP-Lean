/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.EuclideanSpan
public import CVPBase.Lattice.OrthogonalQuotient
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Data.Rat.BigOperators

/-!
# Rational versus real orthogonal projection

The embedding intertwines the exact dot-product projection and the
orthogonal projection in Mathlib's Euclidean space. This generalizes
the geometric comparison used for rational Gram–Schmidt in Yiming Gao,
`LinftySVP/Preprocessing/RationalGS.lean`, Apache-2.0. See `NOTICE.md`.
-/

public section

namespace CVPBase
open scoped Matrix RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {K : Submodule ℤ (ι → ℚ)} {x : ι → ℚ}

/-- Rational dot products agree with real inner products after embedding. -/
theorem inner_euclideanEmbedding (x y : ι → ℚ) :
    ⟪euclideanEmbedding x, euclideanEmbedding y⟫ = ((x ⬝ᵥ y : ℚ) : ℝ) := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

omit [Fintype ι] in
/-- Rational combinations of lattice points land in their real span. -/
theorem euclideanEmbedding_mem_span (hx : x ∈ rationalSpan K) :
    euclideanEmbedding x ∈ euclideanSpan K := by
  obtain ⟨a, ha, hax⟩ := mem_rationalSpan_iff.mp hx
  apply ((euclideanSpan K).smul_mem_iff (Int.cast_ne_zero.mpr ha : (a : ℝ) ≠ 0)).mp
  rw [Int.cast_smul_eq_zsmul, ← map_zsmul]
  exact Submodule.subset_span ⟨_, hax, rfl⟩

/-- Orthogonality to the rational span implies orthogonality to the entire real span. -/
theorem euclideanEmbedding_mem_orthogonal (hx : x ∈ rationalOrthogonal (rationalSpan K)) :
    euclideanEmbedding x ∈ (euclideanSpan K)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, hz, rfl⟩ := hy
    rw [inner_euclideanEmbedding, mem_rationalOrthogonal_iff.mp hx z (mem_rationalSpan hz),
      Rat.cast_zero]
  | zero => exact inner_zero_left _
  | add _ _ _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
  | smul a _ _ hu => rw [inner_smul_left, hu, mul_zero]

/-- The rational projection is exactly the Euclidean projection onto the orthogonal complement. -/
theorem euclideanEmbedding_projectAway (K : Submodule ℤ (ι → ℚ)) (x : ι → ℚ) :
    euclideanEmbedding (projectAway (rationalSpan K) x) =
      (euclideanSpan K)ᗮ.starProjection (euclideanEmbedding x) := by
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
    (euclideanEmbedding_mem_orthogonal (projectAway_mem _ _))
  rw [Submodule.orthogonal_orthogonal, ← map_sub]
  exact euclideanEmbedding_mem_span (sub_projectAway_mem _ _)

/-- The projected vector has at most the original Euclidean length. -/
theorem norm_euclideanEmbedding_projectAway_le (K : Submodule ℤ (ι → ℚ)) (x : ι → ℚ) :
    ‖euclideanEmbedding (projectAway (rationalSpan K) x)‖ ≤ ‖euclideanEmbedding x‖ := by
  rw [euclideanEmbedding_projectAway]
  exact Submodule.norm_starProjection_apply_le _ _

end CVPBase
