import ExactCVP.ReleaseTaylor

/-! # Absolute dyadic error with an approximate Machin endpoint -/
noncomputable section
namespace CVPRelease.Taylor
open CVPRelease.Series

theorem exp_discount {a b : ℝ} (ha : 0 ≤ a) (le : a ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ b-a := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg le)))]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos (-a)).le
  rw [← Real.exp_add, show -a+(a-b) = -b by ring] at h
  have h' := mul_le_of_le_one_left (sub_nonneg.mpr le)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
  linarith only [h,h']

theorem pi_discount {p x : ℝ} {h : ℕ}
    (hp : 0 ≤ p) (hle : p ≤ Real.pi) (prec : Real.pi - p ≤ (1/2:ℝ)^(precision h))
    (hx : 0 ≤ x) (small : x ≤ h) :
    |Real.exp (-(p*x)) - Real.exp (-Real.pi * x)| ≤ (1/2:ℝ)^(h+2) := by
  rw [neg_mul]
  refine (exp_discount (mul_nonneg hp hx) (mul_le_mul_of_nonneg_right hle hx)).trans ?_
  have h2 : (h:ℝ) ≤ 2^h := by exact_mod_cast (Nat.lt_two_pow_self (n:=h)).le
  rw [← sub_mul]
  refine (mul_le_mul prec (small.trans h2) hx (by positivity)).trans ?_
  rw [one_div_pow, one_div_pow, div_mul_eq_mul_div, one_mul]
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold precision; omega)

theorem combine {p x : ℝ} {h : ℕ}
    (hp : 0 ≤ p) (hle : p ≤ Real.pi) (prec : Real.pi - p ≤ (1/2:ℝ)^(precision h))
    (hx : 0 ≤ x) (small : x ≤ h) {m : ℕ}
    (rounded : |(m:ℝ) / 2^h - (sum (p*x) (terms h))⁻¹| ≤ (1/2:ℝ)^(h+1)) :
    |(m:ℝ) / 2^h - Real.exp (-Real.pi * x)| ≤ (1/2:ℝ)^h := by
  have hs : p*x ≤ 4*h :=
    mul_le_mul (hle.trans Real.pi_lt_four.le) small hx (by norm_num)
  have a := Taylor.small (mul_nonneg hp hx) hs
  have b := pi_discount hp hle prec hx small
  refine (abs_sub_le _ ((sum (p*x) (terms h))⁻¹) _).trans ?_
  refine (add_le_add rounded ((abs_sub_le _ (Real.exp (-(p*x))) _).trans (add_le_add a b))).trans ?_
  rw [pow_succ, pow_succ _ (h+1), pow_succ]
  linarith

end CVPRelease.Taylor
