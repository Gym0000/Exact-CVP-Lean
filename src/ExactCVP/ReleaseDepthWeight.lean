import ExactCVP.ReleaseDepthGrowth

/-!
# Weights specified by logarithmic growth

The majorant may be shared by many different weights at a given rank. This
keeps the eventual threshold independent of the depth and the choice of a
weight satisfying the bound.
-/

namespace CVPRelease.Depth

open CVP.Parameters Filter Asymptotics

variable {n J M w : ℕ} {A ε W : ℝ}

/-- Cancel one logarithmic factor against the padding, and use the second
one to absorb the constant in the logarithmic estimate. -/
theorem log_scale_le (hn : 0 < n) (hε : 0 < ε) (hA : A ≤ ε * ell n) :
    A * ((n : ℝ) / (ell n : ℝ) ^ 2) ≤ ε * padding n := by
  have he : (0 : ℝ) < ell n := by exact_mod_cast ell_pos hn
  calc
    _ ≤ ε * ell n * ((n : ℝ) / (ell n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    _ = ε * ((n : ℝ) / ell n) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_ell_le_padding n) hε.le

theorem eventually_log_scale_le (A : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A * ((n : ℝ) / (ell n : ℝ) ^ 2) ≤ ε * padding n := by
  have he : Tendsto (fun n => (ell n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_ell
  filter_upwards [eventually_gt_atTop 0, he.eventually (eventually_ge_atTop (A / ε))]
    with n hn h
  exact log_scale_le hn hε ((div_le_iff₀' hε).mp h)

/-- This comparison uses the exact upstream integer ceiling. -/
theorem log_scale_small :
    (fun n : ℕ => (n : ℝ) / (ell n : ℝ) ^ 2) =o[atTop] (fun n => (padding n : ℝ)) := by
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [eventually_log_scale_le 1 hε] with n h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (by positivity)]
  exact (one_mul _).symm.trans_le h

/-- Even a two-sided big-O estimate on a logarithmic majorant gives
the one-sided bound needed by the tree. -/
theorem eventually_log_le_half {g : ℕ → ℝ}
    (hg : g =O[atTop] (fun n => (n : ℝ) / (ell n : ℝ) ^ 2)) :
    ∀ᶠ n in atTop, g n ≤ (padding n : ℝ) / 2 := by
  have h := hg.trans_isLittleO log_scale_small
  filter_upwards [h.bound (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast, one_div, inv_mul_eq_div] at hn
  exact (le_abs_self _).trans hn

theorem weight_le_of_log_le (hM : M = 4 ^ J) (hw : (2 * J + 1) * J + 4 ≤ w)
    (hlog : Real.logb 2 W ≤ (w : ℝ) / 2) :
    2 * (M : ℝ) * W ≤ (2 : ℝ) ^ w := by
  apply weight_le hM hw
  rcases le_or_gt W 0 with hW | hW
  · exact hW.trans (by positivity)
  exact (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hW).mp hlog

/-- With a fixed constant, the weight can be chosen after the dimension,
depth, multiplicity and any other parameters. Only an upper bound is used. -/
theorem eventually_weight_le_of_log_bound (A : ℝ) :
    ∀ᶠ n in atTop, ∀ J ≤ maxDepth n, ∀ M : ℕ, M = 4 ^ J →
      ∀ W : ℝ, Real.logb 2 W ≤ A * ((n : ℝ) / (ell n : ℝ) ^ 2) →
        2 * (M : ℝ) * W ≤ (2 : ℝ) ^ padding n := by
  filter_upwards [eventually_depth_bits,
    eventually_log_scale_le A (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn h J hJ M hM W hW
  rw [one_div, inv_mul_eq_div] at h
  exact weight_le_of_log_le hM (hn J hJ) (hW.trans h)

/-- A single big-O envelope for the log weights permits arbitrary
dependence of the weight on the projected instance at each rank. -/
theorem eventually_weight_le_of_majorant {g : ℕ → ℝ}
    (hg : g =O[atTop] (fun n => (n : ℝ) / (ell n : ℝ) ^ 2)) :
    ∀ᶠ n in atTop, ∀ J ≤ maxDepth n, ∀ M : ℕ, M = 4 ^ J →
      ∀ W : ℝ, Real.logb 2 W ≤ g n → 2 * (M : ℝ) * W ≤ (2 : ℝ) ^ padding n := by
  filter_upwards [eventually_depth_bits, eventually_log_le_half hg] with n hn h J hJ M hM W hW
  exact weight_le_of_log_le hM (hn J hJ) (hW.trans h)

/-- Direct specialization to a weight sequence with the given log growth. -/
theorem eventually_weight_le_of_isBigO {W : ℕ → ℝ}
    (hW : (fun n => Real.logb 2 (W n)) =O[atTop] (fun n => (n : ℝ) / (ell n : ℝ) ^ 2)) :
    ∀ᶠ n in atTop, ∀ J ≤ maxDepth n, ∀ M : ℕ, M = 4 ^ J →
      2 * (M : ℝ) * W n ≤ (2 : ℝ) ^ padding n := by
  filter_upwards [eventually_weight_le_of_majorant hW] with n hn J hJ M hM
  exact hn J hJ M hM (W n) le_rfl

end CVPRelease.Depth
