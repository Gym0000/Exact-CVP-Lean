import ExactCVP.ReleasePick
import ExactCVP.ReleaseFlagWindow
import ExactCVP.ReleaseLight
import ExactCVP.ReleaseLeafWidth
import ExactCVP.ReleaseNextStep

/-!
# A uniform next scale for the projected lattice

* `step_spec` certifies the rational computation at every positive budget.
  Its `ProjectionSpec` gives the exact rank, discreteness, finite Gaussian
  mass and dyadic bound at the window width. The `SuffixSpec` gives the
  inputs for the same computation on the remaining columns.
* `chosen_projection` states the rank and mass bounds directly for all
  `m ≤ n`, including the empty basis at budget zero.
* `initial_step` saves at least `16 * d` dimensions for any reduction
  satisfying the initial lower log-ratio bound.
* `eventually_next` uses one dimension threshold for every smaller current
  rank, ambient space, basis, positive variance and next depth. The single
  successor witness gives both strict progress and the full padding bound.
-/

namespace CVPRelease.Next

open CVP.FlagBasis CVP.GaussianMass CVP.Parameters CVP.RankGap Filter
open Pick ShortRank

universe u

/-- The original budget `n` pays for all next depths, including the maximum,
after any cut on `m ≤ n` columns. The next search reads the exact rational
tail and retains `n`. Its variance is selected before the depth is quantified.

`ProjectionSpec.initial` supplies the initial saving when applicable, and
`ScaleSpec.larger` gives the actual suffix minimum bound and mass at most
two whenever the returned square root strictly exceeds the window width. -/
theorem eventually_next :
    ∀ᶠ n in atTop, ∀ {m : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (L : AddSubgroup E) (B : (Fin m → ℝ) →ₗ[ℝ] E)
      (xs : Fin m → ℚ) (sSq : ℚ),
      m ≤ n → Function.Injective B → (L : Set E) = lattice B → TwoHKZ L B →
      (∀ a, (xs a : ℝ) = gsSquared B a) → 0 < sSq →
      let s := Real.sqrt sSq
      let i := choose xs sSq n
      let t := (lowerCut xs sSq n i).val
      let S := flag B t
      let P := projectedGroup L S
      ProjectionSpec L B s n i t ∧ SuffixSpec L B xs t ∧
        (afterCut xs sSq n i t = none ↔ t = m) ∧
        (t = m → P = ⊥ ∧ ∀ u : ℝ, FiniteMass (P : Set E) u ∧ mass (P : Set E) u = 1) ∧
        (∀ J ≤ maxDepth n, 4 * 4 ^ J * mass (P : Set E) (w s n i) ≤ (2 : ℝ) ^ padding n) ∧
        ∀ ht : t < m, ∃ v : ℚ, afterCut xs sSq n i t = some v ∧
          SuccessorSpec xs B s n i ⟨t, ht⟩ v ∧
          let s' := Real.sqrt v
          ScaleSpec L B s n i ⟨t, ht⟩ s' ∧
          t < k B (r s' n (choose (suffixData xs t) v n)) ∧
          ∀ J' ≤ maxDepth n, 4 * 4 ^ J' * mass (P : Set E) s' ≤ (2 : ℝ) ^ padding n := by
  filter_upwards [eventually_gt_atTop 0, eventually_four_weight] with n hn hpay
  intro m E _ _ _ L B xs sSq hm hB hL hHKZ hx hs s i t S P
  obtain ⟨H, htail, hstop, hfull, hnext⟩ := step_spec L B xs sSq hB hL hHKZ hm hn hs hx
  refine ⟨H, htail, hstop, hfull, fun J hJ => hpay J hJ _ H.mass_le, fun ht => ?_⟩
  obtain ⟨v, hv, hw, hscale, hprogress⟩ := hnext ht
  exact ⟨v, hv, hw, hscale, hprogress, fun J' hJ' => hpay J' hJ' _ hscale.mass_le⟩

end CVPRelease.Next
