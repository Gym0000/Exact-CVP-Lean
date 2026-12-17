module

public import GDD.External.Pi.MachinDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Computable rational intervals for π -/

public section

namespace GDD.External.Pi

@[simp] theorem arctanPartialSum_zero (x : ℚ) : arctanPartialSum x 0 = 0 := by
  simp [arctanPartialSum]

theorem arctanPartialSum_succ (x : ℚ) (n : ℕ) :
    arctanPartialSum x (n + 1) = arctanPartialSum x n +
      (-1 : ℚ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℚ) :=
  Finset.sum_range_succ _ _

/-- Machin's identity in the normalization used for the rational endpoints. -/
theorem machin_formula : Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
  have h := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  simp only [← one_div] at h
  linarith only [h]

private theorem cast_arctanPartialSum (x : ℚ) (n : ℕ) :
    (arctanPartialSum x n : ℝ) =
      ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * ((x : ℝ) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) := by
  simp only [arctanPartialSum, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, mul_div_assoc]

/-- Even and odd truncations bound arctangent from below and above, respectively. -/
theorem arctan_bounds {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    (arctanPartialSum x (2 * m) : ℝ) ≤ Real.arctan (x : ℝ) ∧
      Real.arctan (x : ℝ) ≤ (arctanPartialSum x (2 * m + 1) : ℝ) := by
  have hx0' : (0 : ℝ) ≤ x := by exact_mod_cast hx0
  have hx1' : (x : ℝ) < 1 := by exact_mod_cast hx1
  have hnorm : ‖(x : ℝ)‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hx0']
  have hsum := (Real.hasSum_arctan hnorm).tendsto_sum_nat
  simp_rw [mul_div_assoc] at hsum
  have hterm : Antitone (fun i : ℕ => (x : ℝ) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) := by
    intro i j hij
    have hdegree : 2 * i + 1 ≤ 2 * j + 1 := by omega
    exact div_le_div₀ (pow_nonneg hx0' _) (pow_le_pow_of_le_one hx0' hx1'.le hdegree)
      (by positivity) (by exact_mod_cast hdegree)
  simp only [cast_arctanPartialSum]
  exact ⟨hterm.alternating_series_le_tendsto hsum m, hterm.tendsto_le_alternating_series hsum m⟩

/-- The rational Machin interval contains π at every natural precision. -/
theorem machin_bounds (j : ℕ) : (lo j : ℝ) ≤ Real.pi ∧ Real.pi ≤ (hi j : ℝ) := by
  have h5 := arctan_bounds (x := 1 / 5) (by norm_num) (by norm_num) (j + 1)
  have h239 := arctan_bounds (x := 1 / 239) (by norm_num) (by norm_num) (j + 1)
  simp only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h5 h239
  rw [machin_formula]
  simp only [lo, hi, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
  exact ⟨by linarith only [h5.1, h239.2], by linarith only [h5.2, h239.1]⟩

private theorem arctan_gap_le {x : ℚ} (hx0 : 0 ≤ x) (hx5 : x ≤ 1 / 5) (m : ℕ) :
    arctanPartialSum x (2 * m + 1) - arctanPartialSum x (2 * m) ≤ (1 / 5 : ℚ) ^ (4 * m + 1) := by
  rw [arctanPartialSum_succ, add_sub_cancel_left,
    show (-1 : ℚ) ^ (2 * m) = 1 by simp [pow_mul], one_mul,
    show 2 * (2 * m) + 1 = 4 * m + 1 by omega]
  exact (div_le_self (pow_nonneg hx0 _) (by exact_mod_cast (show 1 ≤ 4 * m + 1 by omega))).trans
    (pow_le_pow_left₀ hx0 hx5 _)

/-- The rational interval at precision `j` has width at most `2⁻ʲ`. -/
theorem machin_width_le (j : ℕ) : hi j - lo j ≤ (1 / 2 : ℚ) ^ j := by
  let m := j + 1
  have h5 := arctan_gap_le (x := 1 / 5) (by norm_num) le_rfl m
  have h239 := arctan_gap_le (x := 1 / 239) (by norm_num) (by norm_num) m
  have hwidth : hi j - lo j ≤ 20 * (1 / 5 : ℚ) ^ (4 * m + 1) := by
    unfold hi lo
    change 16 * arctanPartialSum _ (2 * m + 1) - 4 * arctanPartialSum _ (2 * m) -
        (16 * arctanPartialSum _ (2 * m) - 4 * arctanPartialSum _ (2 * m + 1)) ≤ _
    linarith only [h5, h239]
  refine hwidth.trans ?_
  rw [show 4 * m + 1 = 4 * j + 5 by dsimp [m]; omega, pow_add, pow_mul, ← mul_assoc, mul_right_comm]
  calc
    20 * (1 / 5 : ℚ) ^ 5 * ((1 / 5 : ℚ) ^ 4) ^ j ≤ 1 * ((1 / 5 : ℚ) ^ 4) ^ j :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ (1 / 2 : ℚ) ^ j := by
      rw [one_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) j

end GDD.External.Pi
