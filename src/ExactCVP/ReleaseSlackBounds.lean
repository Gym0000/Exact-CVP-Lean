import CVP.CircleKeys
import CVP.PowerSlack
import CVP.TreeInventory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Uniform error bounds for the circular doubling chain

One level incurs at most ⌈j/3⌉ factors of the shear defect. We first
replace these factors by a single error independent of the level.
A second application of the same estimate prices all internal nodes
of a binary tree and one additional comparison of key masses.
-/

noncomputable section

namespace CVPRelease.Slack

open CVP.ParityLift CVP.BilinearError

/-- The common relative error, with natural number division in the exponent. -/
def zeta (J d : ℕ) : ℝ := (J : ℝ) * ((2 : ℝ) ^ (d / 2 : ℕ))⁻¹

theorem zeta_nonneg (J d : ℕ) : 0 ≤ zeta J d := by
  unfold zeta
  positivity

/-- Rounding the exponent down gives an upper bound even when d is odd. -/
theorem defect_le_dyadic (d : ℕ) :
    defect d ≤ ((2 : ℝ) ^ (d / 2 : ℕ))⁻¹ := by
  have h : (↑(d / 2 : ℕ) : ℝ) * 2 ≤ d := by
    exact_mod_cast Nat.div_mul_le_self d 2
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  exact CVP.Parameters.expTwo_le (by linarith only [h])

variable {J d j h : ℕ}

/-- The scaled budget includes the full tree height. -/
theorem scaled_zeta_le_quarter (hd : 8 * (J + 1) ≤ d) (hh : h ≤ J) :
    (2 : ℝ) ^ h * zeta J d ≤ 1 / 4 :=
  scaled_error_le_quarter J d h hh hd _ (zeta_nonneg J d) le_rfl

theorem zeta_le_quarter (hd : 8 * (J + 1) ≤ d) : zeta J d ≤ 1 / 4 := by
  simpa only [pow_zero, one_mul] using scaled_zeta_le_quarter hd (Nat.zero_le J)

/-- Bernoulli gives a lower factor. Multiplying by the upper factor
costs at most one since each paired factor is 1 - z². -/
theorem power_bounds_of_budget {z q : ℝ} {n : ℕ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hq : (n : ℝ) * z ≤ q) :
    1 - q ≤ (1 - z) ^ n ∧ (1 + z) ^ n * (1 - q) ≤ 1 := by
  have hl := (sub_le_sub_left hq 1).trans (bernoulli_one_sub_induction z hz' n)
  refine ⟨hl, ?_⟩
  have hp : 0 ≤ 1 + z := add_nonneg zero_le_one hz
  calc
    (1 + z) ^ n * (1 - q) ≤ (1 + z) ^ n * (1 - z) ^ n :=
      mul_le_mul_of_nonneg_left hl (pow_nonneg hp _)
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg hp (sub_nonneg.mpr hz'))
        (by linarith only [sq_nonneg z])

/-- Up to depth J the total linear cost of one level is at most half
the common error. The other half absorbs higher powers of the defect. -/
theorem level_budget (hJ : 4 ≤ J) (hj : j ≤ J) :
    (↑((j + 2) / 3 : ℕ) : ℝ) * defect d ≤ zeta J d / 2 := by
  have hc : 2 * (↑((j + 2) / 3 : ℕ) : ℝ) ≤ J := by
    exact_mod_cast (show 2 * ((j + 2) / 3) ≤ J by omega)
  have hm := mul_le_mul hc (defect_le_dyadic d) (defect_bounds d).1.le (Nat.cast_nonneg J)
  unfold zeta
  linarith only [hm]

/-- Flatten the two factors in `CVP.CircleKeys.simultaneous` at every level. -/
theorem defect_power_bounds (hJ : 4 ≤ J) (hd : 8 * (J + 1) ≤ d) (hj : j ≤ J) :
    1 - zeta J d ≤ (1 - defect d) ^ ((j + 2) / 3) ∧
    (1 + defect d) ^ ((j + 2) / 3) ≤ 1 + zeta J d := by
  have hz := zeta_nonneg J d
  have hq := zeta_le_quarter hd
  obtain ⟨hl, hu⟩ := power_bounds_of_budget (defect_bounds d).1.le (defect_bounds d).2
    (level_budget hJ hj)
  refine ⟨le_trans (by linarith only [hz]) hl, ?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < 1 - zeta J d / 2 by linarith only [hq])
  exact hu.trans (by linarith only [mul_nonneg hz (show 0 ≤ 1 - zeta J d by linarith only [hq])])

/-- The scaled estimate controls any number of factors up to 2^h. -/
theorem power_bounds (hd : 8 * (J + 1) ≤ d) (hh : h ≤ J) {n : ℕ} (hn : n ≤ 2 ^ h) :
    3 / 4 ≤ (1 - zeta J d) ^ n ∧ (1 + zeta J d) ^ n ≤ 4 / 3 := by
  have hz := zeta_nonneg J d
  have hz' : zeta J d ≤ 1 := by linarith only [zeta_le_quarter hd]
  have hn' : (n : ℝ) ≤ (2 : ℝ) ^ h := by exact_mod_cast hn
  have hq := (mul_le_mul_of_nonneg_right hn' hz).trans (scaled_zeta_le_quarter hd hh)
  obtain ⟨hl, hu⟩ := power_bounds_of_budget hz hz' hq
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

/-- The lower estimate counts internal nodes. The upper estimate also
pays for the extra key comparison, including at height zero. -/
theorem propagated_bounds (hd : 8 * (J + 1) ≤ d) (hh : h ≤ J) :
    3 / 4 ≤ (1 - zeta J d) ^ (2 ^ h - 1 : ℕ) ∧
    (1 + zeta J d) ^ (2 ^ h - 1 : ℕ) * (1 + zeta J d) ≤ 4 / 3 := by
  refine ⟨(power_bounds hd hh (Nat.sub_le _ 1)).1, ?_⟩
  rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow h 2 (by decide))]
  exact (power_bounds hd hh le_rfl).2

/-- Width after j steps from the root of the averaging tree. -/
def r (s : ℝ) (j : ℕ) : ℝ := (Real.sqrt 2) ^ j * s

variable {s : ℝ}

theorem r_pos (hs : 0 < s) (j : ℕ) : 0 < r s j :=
  mul_pos (pow_pos (Real.sqrt_pos.2 (by norm_num)) _) hs

/-- Two averaging steps double the width. -/
theorem r_add_two (s : ℝ) (j : ℕ) : r s (j + 2) = 2 * r s j := by
  rw [r, r, pow_add, Real.sq_sqrt (by norm_num), mul_comm _ (2 : ℝ), mul_assoc]

/-- At a nonroot key the half-width is exactly the preceding width. -/
theorem key_width (s : ℝ) (hj : 1 ≤ j) : r s (j + 1) / 2 = r s (j - 1) := by
  rw [show j + 1 = (j - 1) + 2 by omega, r_add_two, mul_div_cancel_left₀ _ (by norm_num)]

/-- Every two steps supply one full power of two in the width. -/
theorem two_pow_mul_le_r (hs : 0 < s) {k : ℕ} (hk : 2 * k ≤ j) :
    (2 : ℝ) ^ k * s ≤ r s j := by
  apply mul_le_mul_of_nonneg_right _ hs.le
  calc
    (2 : ℝ) ^ k = (Real.sqrt 2) ^ (2 * k) := by
      rw [pow_mul, Real.sq_sqrt (by norm_num)]
    _ ≤ (Real.sqrt 2) ^ j := pow_le_pow_right₀ (Real.one_le_sqrt.mpr (by norm_num)) hk

end CVPRelease.Slack
