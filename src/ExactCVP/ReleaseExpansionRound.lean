import ExactCVP.ReleaseSeries
import Mathlib

/-!
# Rounding the reciprocal of an integer fraction

The residual in integer units determines which side of a half-integer is
included. It also gives a certificate usable before casting to the reals.
-/

namespace CVPRelease.Expansion

open Series

variable {a : ExpSum}

/-- Under the positivity hypotheses the final conversion to a natural number
preserves the integer quotient exactly. -/
theorem round_cast (h : ℕ) (hd : 0 < a.den) (hn : 0 < a.num) :
    (Series.round h a : ℤ) =
      ((2 : ℤ) ^ (h + 1) * a.den + a.num) / (2 * a.num) := by
  change ((((↑((2 : ℕ) ^ (h + 1)) : ℤ) * a.den + a.num) / (2 * a.num)).toNat : ℤ) = _
  rw [Nat.cast_pow, Nat.cast_ofNat, Int.toNat_of_nonneg (by positivity)]

/-- Twice the scaled rounding residual, in units of the input numerator.
The strict lower bound and closed upper bound express rounding ties up. -/
theorem round_residual (h : ℕ) (hd : 0 < a.den) (hn : 0 < a.num) :
    -a.num < 2 * a.num * (Series.round h a : ℤ) - 2 ^ (h + 1) * a.den ∧
    2 * a.num * (Series.round h a : ℤ) - 2 ^ (h + 1) * a.den ≤ a.num := by
  rw [round_cast h hd hn]
  have hp : 0 < 2 * a.num := by positivity
  have he := Int.emod_add_mul_ediv (2 ^ (h + 1) * a.den + a.num) (2 * a.num)
  have h₀ := Int.emod_nonneg (2 ^ (h + 1) * a.den + a.num) hp.ne'
  have h₁ := Int.emod_lt_of_pos (2 ^ (h + 1) * a.den + a.num) hp
  omega

/-- A fraction of at most one gives a count fitting in the dyadic grid,
including the top endpoint. -/
theorem round_le (h : ℕ) (hd : 0 < a.den) (hdn : a.den ≤ a.num) :
    Series.round h a ≤ 2 ^ h := by
  have hn := lt_of_lt_of_le hd hdn
  have hu := (round_residual h hd hn).2
  by_contra! hlt
  have hs : 2 ^ h + 1 ≤ Series.round h a := hlt
  have hs' : (2 : ℤ) ^ h + 1 ≤ (Series.round h a : ℤ) := by exact_mod_cast hs
  have hm := mul_le_mul_of_nonneg_left hs' (show 0 ≤ 2 * a.num by positivity)
  have hc := mul_le_mul_of_nonneg_left hdn (show 0 ≤ (2 : ℤ) ^ (h + 1) by positivity)
  rw [pow_succ] at hu hc
  linarith only [hu, hm, hc, hn]

theorem round_bounds (h : ℕ) (hd : 0 < a.den) (hdn : a.den ≤ a.num) :
    0 ≤ Series.round h a ∧ Series.round h a ≤ 2 ^ h :=
  ⟨Nat.zero_le _, round_le h hd hdn⟩

/-- Signed error bounds with the exact convention at a half-grid point.
This estimate needs only positivity of the two registers. -/
theorem round_error_interval (h : ℕ) (hd : 0 < a.den) (hn : 0 < a.num) :
    -(1 / 2 : ℝ) ^ (h + 1) <
        (Series.round h a : ℝ) / 2 ^ h - (a.den : ℝ) / a.num ∧
    (Series.round h a : ℝ) / 2 ^ h - (a.den : ℝ) / a.num ≤
        (1 / 2 : ℝ) ^ (h + 1) := by
  obtain ⟨hl, hu⟩ := round_residual h hd hn
  have hl' : -(a.num : ℝ) <
      2 * a.num * (Series.round h a : ℝ) - 2 ^ (h + 1) * a.den := by exact_mod_cast hl
  have hu' : 2 * a.num * (Series.round h a : ℝ) - 2 ^ (h + 1) * a.den ≤
      (a.num : ℝ) := by exact_mod_cast hu
  have hn' : 0 < (a.num : ℝ) := by exact_mod_cast hn
  rw [pow_succ] at hl' hu'
  rw [div_pow, one_pow, pow_succ]
  constructor <;> field_simp <;> linarith only [hl', hu']

/-- The reciprocal is approximated to within half a unit in the last place. -/
theorem round_error (h : ℕ) (hd : 0 < a.den) (hdn : a.den ≤ a.num) :
    |(Series.round h a : ℝ) / 2 ^ h - (a.den : ℝ) / a.num| ≤
      (1 / 2 : ℝ) ^ (h + 1) := by
  obtain ⟨hl, hu⟩ := round_error_interval h hd (lt_of_lt_of_le hd hdn)
  exact abs_le.mpr ⟨hl.le, hu⟩

/-- Range and half-grid accuracy for rounding any admissible fraction. -/
theorem round_spec (h : ℕ) (hd : 0 < a.den) (hdn : a.den ≤ a.num) :
    0 ≤ Series.round h a ∧ Series.round h a ≤ 2 ^ h ∧
    |(Series.round h a : ℝ) / 2 ^ h - (a.den : ℝ) / a.num| ≤ (1 / 2 : ℝ) ^ (h + 1) :=
  ⟨Nat.zero_le _, round_le h hd hdn, round_error h hd hdn⟩

end CVPRelease.Expansion
