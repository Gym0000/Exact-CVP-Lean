module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace G2.CoinRounding

-- Integer rounding introduces an error of at most two units.
theorem round_integer_error (i : ℕ) :
    4 * ((i + 2) / 4) ≤ i + 2 ∧
    i ≤ 4 * ((i + 2) / 4) + 2 := by
  omega

theorem round_dyadic (h i : ℕ) (x : ℝ)
    (hi : i ≤ 2 ^ (h + 2))
    (he : |(i : ℝ) / ((2 ^ (h + 2) : ℕ) : ℝ) - x| ≤
      (1 / 2 : ℝ) ^ (h + 1)) :
    (i + 2) / 4 ≤ 2 ^ h ∧
    |(((i + 2) / 4 : ℕ) : ℝ) / ((2 ^ h : ℕ) : ℝ) - x| ≤
      (1 / 2 : ℝ) ^ h := by
  have hp : (2 : ℕ) ^ (h + 2) = 2 ^ h * 4 := by
    norm_num [pow_add]
  obtain ⟨hl, hu⟩ := round_integer_error i
  constructor
  · rw [hp] at hi
    omega
  · have hd : (0 : ℝ) < ((2 ^ (h + 2) : ℕ) : ℝ) := by
      positivity
    have hl' :
        (4 : ℝ) * (((i + 2) / 4 : ℕ) : ℝ) ≤ (i : ℝ) + 2 := by
      exact_mod_cast hl
    have hu' :
        (i : ℝ) ≤ 4 * (((i + 2) / 4 : ℕ) : ℝ) + 2 := by
      exact_mod_cast hu
    -- Express both fractions over the finer denominator.
    have hscale :
        (((i + 2) / 4 : ℕ) : ℝ) / ((2 ^ h : ℕ) : ℝ) =
        (4 * (((i + 2) / 4 : ℕ) : ℝ)) /
          ((2 ^ (h + 2) : ℕ) : ℝ) := by
      apply (div_eq_div_iff (by positivity) hd.ne').2
      rw [hp, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hbudget :
        (1 / 2 : ℝ) ^ (h + 1) =
          2 / ((2 ^ (h + 2) : ℕ) : ℝ) := by
      rw [div_pow, one_pow]
      apply (div_eq_div_iff (by positivity) hd.ne').2
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ (2 : ℝ) (h + 1)]
      ring
    -- The rounding error consumes exactly one finer error budget.
    have herr :
        |(((i + 2) / 4 : ℕ) : ℝ) / ((2 ^ h : ℕ) : ℝ) -
          (i : ℝ) / ((2 ^ (h + 2) : ℕ) : ℝ)| ≤
          (1 / 2 : ℝ) ^ (h + 1) := by
      rw [hscale, ← sub_div, abs_div, abs_of_pos hd, hbudget]
      apply div_le_div_of_nonneg_right _ hd.le
      rw [abs_le]
      constructor <;> linarith only [hl', hu']
    calc
      _ ≤ |(((i + 2) / 4 : ℕ) : ℝ) / ((2 ^ h : ℕ) : ℝ) -
            (i : ℝ) / ((2 ^ (h + 2) : ℕ) : ℝ)| +
          |(i : ℝ) / ((2 ^ (h + 2) : ℕ) : ℝ) - x| :=
        abs_sub_le _ _ _
      _ ≤ (1 / 2 : ℝ) ^ (h + 1) + (1 / 2 : ℝ) ^ (h + 1) :=
        add_le_add herr he
      _ = (1 / 2 : ℝ) ^ h := by
        rw [pow_succ]
        ring

end G2.CoinRounding

end
