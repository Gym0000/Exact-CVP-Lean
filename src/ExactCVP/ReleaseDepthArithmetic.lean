import CVP.TreeInventory
import CVP.UniformRate
import Mathlib

/-!
# Exact bounds for a finite randomized tree

The tree has multiplicity `M = 4^J`. All counts and differences of ranks are
natural numbers, including when the reduction exceeds the projected rank.
The rate and weight bounds are inequalities in the reals.
-/

namespace CVPRelease.Depth

open CVP.Parameters

variable {m d J M w : ℕ} {r W : ℝ}

/-- The branching factor expressed in bits, before raising it to the depth. -/
theorem branching_eq (hM : M = 4 ^ J) : 2 * (M : ℝ) = (2 : ℝ) ^ (2 * J + 1) := by
  rw [hM, Nat.cast_pow, Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num,
    ← pow_mul, pow_succ']

/-- The cap comparison only needs two bits beyond the multiplicity exponent. -/
theorem four_mul_pow_le_of_bits (hd : 2 * J + 2 ≤ d) :
    4 * 4 ^ J ≤ (2 : ℕ) ^ d := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The depth condition used by the error estimate implies the cap comparison. -/
theorem four_mul_pow_le (hd : 8 * (J + 1) ≤ d) :
    4 * 4 ^ J ≤ (2 : ℕ) ^ d :=
  four_mul_pow_le_of_bits (by omega)

/-- Real version with a named natural multiplicity. -/
theorem four_mul_cast_le (hM : M = 4 ^ J) (hd : 8 * (J + 1) ≤ d) :
    4 * (M : ℝ) ≤ (2 : ℝ) ^ d := by
  rw [hM]
  exact_mod_cast four_mul_pow_le hd

/-- The rate estimate actually needs just one spare bit. -/
theorem rate_le_of_bits (hM : M = 4 ^ J) (hw : (2 * J + 1) * J + 1 ≤ w)
    (hr : r ≤ (2 : ℝ) ^ (m - d + 1) / M) :
    (2 * (M : ℝ)) ^ J * r ≤ (2 : ℝ) ^ (m - d + w) := by
  have h1 : (1 : ℝ) ≤ M := by
    rw [hM, Nat.cast_pow, Nat.cast_ofNat]
    exact one_le_pow₀ (by norm_num)
  have h : r ≤ (2 : ℝ) ^ (m - d + 1) :=
    hr.trans (div_le_self (by positivity) h1)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2 * (M : ℝ)) ^ J)).trans ?_
  rw [branching_eq hM, ← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The input length budget with the four spare bits of the dimension bound. -/
theorem rate_le (hM : M = 4 ^ J) (hw : (2 * J + 1) * J + 4 ≤ w)
    (hr : r ≤ (2 : ℝ) ^ (m - d + 1) / M) :
    (2 * (M : ℝ)) ^ J * r ≤ (2 : ℝ) ^ (m - d + w) :=
  rate_le_of_bits hM (by omega) hr

/-- The four spare bits also leave at least half the padding for a weight. -/
theorem twice_branching_bits_le (hw : (2 * J + 1) * J + 4 ≤ w) :
    2 * (2 * J + 1) ≤ w := by
  by_cases hJ : 2 ≤ J
  · have := Nat.mul_le_mul_left (2 * J + 1) hJ
    omega
  interval_cases J <;> omega

/-- Exact real exponent version. The available bits may be split unevenly. -/
theorem weight_le_of_bits {b : ℝ} (hM : M = 4 ^ J)
    (hw : ((2 * J + 1 : ℕ) : ℝ) + b ≤ w) (hW : W ≤ (2 : ℝ) ^ b) :
    2 * (M : ℝ) * W ≤ (2 : ℝ) ^ w := by
  refine (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 2 * (M : ℝ))).trans ?_
  rw [branching_eq hM, ← expTwo_nat, ← expTwo_nat w]
  exact (expTwo_add _ b).symm.trans_le (expTwo_le hw)

/-- A weight of at most two to the real half-padding power fits. -/
theorem weight_le (hM : M = 4 ^ J) (hw : (2 * J + 1) * J + 4 ≤ w)
    (hW : W ≤ (2 : ℝ) ^ ((w : ℝ) / 2)) :
    2 * (M : ℝ) * W ≤ (2 : ℝ) ^ w := by
  have h : 2 * ((2 * J + 1 : ℕ) : ℝ) ≤ w := by
    exact_mod_cast twice_branching_bits_le hw
  exact weight_le_of_bits hM (by linarith only [h]) hW

/-- The integer half-padding convention works for odd values of the padding too. -/
theorem weight_le_floor (hM : M = 4 ^ J) (hw : (2 * J + 1) * J + 4 ≤ w)
    (hW : W ≤ (2 : ℝ) ^ (w / 2)) :
    2 * (M : ℝ) * W ≤ (2 : ℝ) ^ w := by
  refine (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 2 * (M : ℝ))).trans ?_
  rw [branching_eq hM, ← pow_add]
  have := twice_branching_bits_le hw
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end CVPRelease.Depth
