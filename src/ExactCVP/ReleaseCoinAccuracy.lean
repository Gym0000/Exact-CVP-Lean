import ExactCVP.ReleaseCoinRun

/-!
Exact and analytic contracts. At positive public precision even the uncut
grid has left endpoint zero beyond the cutoff. At precision zero the cutoff
still meets the error guarantee and can change the returned integer.
-/

namespace CVPRelease.Coin
open GDD.Alg.Exact.Numeric GDD.Coins GDD.Sampling G2.CVPBridge
open scoped Real

theorem score_approximates (x : ℚ) :
    Approximates (scaleA (-x) piA) (-π * (x : ℝ)) :=
  (scaleA_ok (-x) piA_ok).congr_target (by push_cast; ring)

theorem score_error (h x) :
    |((score h x).out.val : ℝ) - -π * (x : ℝ)| ≤ dyadicStep (h+3) := by
  rw [score_val]
  exact score_approximates x (h+3)

/-- The lower endpoint is positive even at precision zero. -/
theorem piA_pos (t : ℕ) : 0 < piA t := by
  have e := (abs_le.mp (piA_ok t)).1
  have d : dyadicStep t ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have pos : (0 : ℝ) < piA t := by linarith only [e, d, Real.pi_gt_three]
  exact_mod_cast pos

/-- Sign of the actual unreduced numerator passed to each comparison. -/
theorem score_sign (h : ℕ) (x : ℚ) :
    ((score h x).out.num ≤ 0 ↔ 0 ≤ x) ∧ ((score h x).out.num < 0 ↔ 0 < x) := by
  let p := piA (h+1+2+(-x).num.natAbs.size)
  have pos : 0 < p := piA_pos _
  have eq : (score h x).out.val = -x * p := score_val h x
  have den : (0 : ℚ) < (score h x).out.den := Nat.cast_pos.mpr (score h x).out.pos
  have weak : -x * p ≤ 0 * p ↔ -x ≤ 0 := mul_le_mul_iff_of_pos_right pos
  have strict : -x * p < 0 * p ↔ -x < 0 := mul_lt_mul_iff_of_pos_right pos
  rw [zero_mul, ← eq, Frac.val, div_le_iff₀ den, zero_mul, neg_nonpos] at weak
  rw [zero_mul, ← eq, Frac.val, div_lt_iff₀ den, zero_mul, neg_neg_iff_pos] at strict
  exact_mod_cast And.intro weak strict

/-- A positive accepted grid index witnesses a log inequality. Each of the
two estimates contributes one step of error at the comparison precision. -/
theorem accepted_log_le {h : ℕ} {x : ℚ} {i : ℤ} (hi : 0 < i)
    (yes : gridTestA (scaleA (-x) piA) (h+1) i = true) :
    Real.log (gridWord (h+2) i : ℝ) ≤ -π * (x : ℝ) + 2*dyadicStep (h+3) := by
  have cmp : logA (gridWord (h+2) i) (h+3) ≤ scaleA (-x) piA (h+3) := by
    simp only [gridTestA, not_le.mpr hi, ite_false] at yes
    split at yes
    · contradiction
    · exact of_decide_eq_true yes
  have pos : 0 < gridWord (h+2) i := by
    unfold gridWord
    exact div_pos (Int.cast_pos.mpr hi) (by positivity)
  have l := (abs_le.mp (logA_ok pos (h+3))).1
  have u := (abs_le.mp (score_approximates x (h+3))).2
  have c := Rat.cast_le (K := ℝ) |>.mpr cmp
  linarith only [l, u, c]

/-- A nonzero fine point has log at least -(h+2). At and above the
positive cutoff, even allowing both comparison errors, this is too large. -/
theorem fine_zero_of_ge {h : ℕ} {x : ℚ} (hp : 0 < h) (hx : (h : ℚ) ≤ x) :
    (fine h x).out.1 = 0 := by
  let i := (fine h x).out.1
  have lo : 0 ≤ i := (fine_range h x).1
  by_contra ne
  have hi : 0 < i := lt_of_le_of_ne lo (Ne.symm ne)
  have up := accepted_log_le hi (fine_bracket h x).1
  have lower : Real.exp (-((h+2 : ℕ) : ℝ)) ≤ (gridWord (h+2) i : ℝ) := by
    apply (exp_neg_nat_le_half_pow (h+2)).trans
    simp only [gridWord, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat,
      div_pow, one_pow]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show (1 : ℤ) ≤ i by omega))
      (by positivity)
  have bot := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le lower)).mpr lower
  have step : dyadicStep (h+3) ≤ 1/16 := by
    rw [dyadicStep, one_div]
    apply inv_anti₀ (by norm_num)
    calc
      (16 : ℝ) = 2^(4 : ℕ) := by norm_num
      _ ≤ 2^(h+3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hp
  have hle : (h : ℝ) ≤ x := by exact_mod_cast hx
  have pi := mul_lt_mul_of_pos_right (show (25 : ℝ)/8 < π by linarith [Real.pi_gt_d2])
    (show 0 < (h : ℝ) by linarith only [h1])
  have px := mul_le_mul_of_nonneg_left hle Real.pi_pos.le
  push_cast at bot
  linarith only [bot, up, step, h1, pi, px]

theorem roundedCoin_zero_of_ge {h : ℕ} {x : ℚ} (hp : 0 < h) (hx : (h : ℚ) ≤ x) :
    roundedCoin h x = 0 := by
  rw [← roundedRun_eq]
  change ((fine h x).out.1.toNat+2)/4 = 0
  rw [fine_zero_of_ge hp hx]
  rfl

/-- For positive precision the shortcut preserves the exact G2 integer everywhere. -/
theorem cutoffRun_eq_of_pos {h : ℕ} (hp : 0 < h) (x : ℚ) :
    (cutoffRun h x).out = roundedCoin h x := by
  rw [cutoffRun_eq]
  split
  · next hx => exact (roundedCoin_zero_of_ge hp hx).symm
  · rfl

theorem cutoff_exp_le {h : ℕ} {x : ℚ} (hx : (h : ℚ) ≤ x) :
    Real.exp (-π * (x : ℝ)) ≤ (1/2 : ℝ)^h := by
  have le : (h : ℝ) ≤ x := by exact_mod_cast hx
  have pi : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have mul := mul_le_mul_of_nonneg_right pi ((Nat.cast_nonneg _).trans le)
  exact (Real.exp_le_exp.mpr (by linarith only [le, mul])).trans (exp_neg_nat_le_half_pow h)

theorem roundedRun_spec (h : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    (roundedRun h x).out ≤ 2^h ∧
    |((roundedRun h x).out : ℝ) / ((2^h : ℕ) : ℝ) - Real.exp (-π * (x : ℝ))| ≤
      (1/2 : ℝ)^h := by
  rw [roundedRun_eq]
  exact roundedCoin_spec h hx

theorem cutoffRun_spec (h : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    (cutoffRun h x).out ≤ 2^h ∧
    |((cutoffRun h x).out : ℝ) / ((2^h : ℕ) : ℝ) - Real.exp (-π * (x : ℝ))| ≤
      (1/2 : ℝ)^h := by
  rw [cutoffRun_eq]
  split
  · next ge =>
    simp only [Nat.zero_le, Nat.cast_zero, zero_div, zero_sub, abs_neg,
      abs_of_pos (Real.exp_pos _), true_and]
    exact cutoff_exp_le ge
  · exact roundedCoin_spec h hx

/-- The exact top of the public range is attained at exponent zero.
The two-unit fine-grid tolerance is absorbed by rounding upward. -/
theorem roundedRun_zero (h : ℕ) : (roundedRun h 0).out = 2^h := by
  refine le_antisymm (roundedRun_range h 0).1 ?_
  have lo := (abs_le.mp (gridCoin_spec (h+1) (x := 0) le_rfl).2).1
  simp only [Rat.cast_zero, mul_zero, Real.exp_zero, Nat.cast_pow, Nat.cast_ofNat,
    div_pow, one_pow] at lo
  have lb : (2 : ℝ)^(h+1+1) ≤ (gridCoin (h+1) 0 : ℝ) + 2 := by
    have pos : 0 < (2 : ℝ)^(h+1+1) := by positivity
    have eq : 1 / (2 : ℝ)^(h+1) = 2 / (2 : ℝ)^(h+1+1) := by
      rw [pow_succ _ (h+1)]
      field_simp
    rw [eq] at lo
    have frac : 1 ≤ ((gridCoin (h+1) 0 : ℝ) + 2) / (2 : ℝ)^(h+1+1) := by
      rw [add_div]
      linarith only [lo]
    simpa only [one_mul] using (le_div_iff₀ pos).mp frac
  have li : (2 : ℕ)^(h+1+1) ≤ gridCoin (h+1) 0 + 2 := by exact_mod_cast lb
  rw [pow_succ, pow_succ] at li
  rw [roundedRun_eq, roundedCoin]
  omega

/-- In particular, a blanket equality of the cutoff coin and the uncut one
would be false without a precision condition. -/
theorem zero_boundary :
    (roundedRun 0 0).out = 1 ∧ (cutoffRun 0 0).out = 0 ∧ (cutoffRun 0 0).ops = 9 :=
  ⟨roundedRun_zero 0, cutoffRun_of_ge (by simp)⟩

end CVPRelease.Coin
