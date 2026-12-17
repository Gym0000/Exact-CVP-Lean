module

public import CVP.BilinearError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

public section
namespace CVP.BilinearError


-- The elementary estimate J ≤ 2^J.
theorem nat_le_two_pow_real (J : ℕ) :
    (J : ℝ) ≤ (2 : ℝ) ^ J := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [pow_succ]
    push_cast
    have h : (1 : ℝ) ≤ (2 : ℝ) ^ J :=
      one_le_pow₀ (by norm_num)
    linarith

-- The scaled error is at most 1/4.
theorem scaled_error_le_quarter
    (J d k : ℕ) (hk : k ≤ J) (hd : 8 * (J + 1) ≤ d)
    (z : ℝ) (_hz : 0 ≤ z)
    (hzJ : z ≤ (J : ℝ) * ((2 : ℝ) ^ (d / 2))⁻¹) :
    (2 : ℝ) ^ k * z ≤ 1 / 4 := by
  have he : k + J + 2 ≤ d / 2 := by omega
  have hp : (2 : ℝ) ^ (k + J + 2) ≤ (2 : ℝ) ^ (d / 2) :=
    pow_le_pow_right₀ (by norm_num) he
  have hJ : (J : ℝ) ≤ (2 : ℝ) ^ J :=
    nat_le_two_pow_real J
  calc
    (2 : ℝ) ^ k * z
        ≤ (2 : ℝ) ^ k * ((J : ℝ) * ((2 : ℝ) ^ (d / 2))⁻¹) :=
          mul_le_mul_of_nonneg_left hzJ (by positivity)
    _ = ((2 : ℝ) ^ k * (J : ℝ)) / (2 : ℝ) ^ (d / 2) := by
          rw [div_eq_mul_inv, mul_assoc]
    _ ≤ 1 / 4 := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ (d / 2))]
          have hm := mul_le_mul_of_nonneg_left hJ
            (by positivity : (0 : ℝ) ≤ 2 ^ k)
          rw [pow_add, pow_add] at hp
          norm_num at hp
          linarith

-- Bernoulli's inequality for 1 - z, proved directly by induction.
theorem bernoulli_one_sub_induction
    (z : ℝ) (hz1 : z ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * z ≤ (1 - z) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    push_cast
    have hnonneg : 0 ≤ 1 - z := by linarith
    have hm : 0 ≤ (m : ℝ) := by positivity
    calc
      1 - ((m : ℝ) + 1) * z
          ≤ (1 - (m : ℝ) * z) * (1 - z) := by
            nlinarith [mul_nonneg hm (sq_nonneg z)]
      _ ≤ (1 - z) ^ m * (1 - z) :=
            mul_le_mul_of_nonneg_right ih hnonneg

-- Both power estimates follow from the scaled error bound alone.
theorem power_bounds_of_scaled_error
    (k : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (hsmall : (2 : ℝ) ^ k * z ≤ 1 / 4) :
    (1 : ℝ) / 2 ≤ (1 - z) ^ (2 ^ k - 1 : ℕ) ∧
    (1 + z) ^ (2 ^ k - 1 : ℕ) * (1 + z) ≤ 2 := by
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k :=
    one_le_pow₀ (by norm_num)
  have hz1 : z ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hpow hz
    linarith

  -- A uniform lower bound for every m ≤ 2^k.
  have hlower (m : ℕ) (hm : m ≤ 2 ^ k) :
      (1 : ℝ) / 2 ≤ (1 - z) ^ m := by
    have hm' : (m : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast hm
    have hmz : (m : ℝ) * z ≤ (2 : ℝ) ^ k * z :=
      mul_le_mul_of_nonneg_right hm' hz
    have hb := bernoulli_one_sub_induction z hz1 m
    linarith

  constructor
  · exact hlower (2 ^ k - 1) (Nat.sub_le _ _)
  · have hkpos : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow _ _ (by decide)
    rw [← pow_succ, Nat.sub_add_cancel hkpos]

    -- (1 + z)^m * (1 - z)^m = (1 - z²)^m ≤ 1.
    have hprod :
        (1 + z) ^ (2 ^ k : ℕ) * (1 - z) ^ (2 ^ k : ℕ) ≤ 1 := by
      rw [← mul_pow]
      apply pow_le_one₀
      · exact mul_nonneg (by linarith) (by linarith)
      · nlinarith [sq_nonneg z]

    have hlo := hlower (2 ^ k) le_rfl
    have hplus : 0 ≤ (1 + z) ^ (2 ^ k : ℕ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlo hplus
    linarith

-- Uniform error budget including the additional comparison of the key masses.
theorem small_error_power_bounds
    (J d k : ℕ) (hk : k ≤ J) (hd : 8 * (J + 1) ≤ d)
    (z : ℝ) (hz : 0 ≤ z)
    (hzJ : z ≤ (J : ℝ) * ((2 : ℝ) ^ (d / 2))⁻¹) :
    (2 : ℝ) ^ k * z ≤ 1 / 4 ∧
    (1 : ℝ) / 2 ≤ (1 - z) ^ (2 ^ k - 1 : ℕ) ∧
    (1 + z) ^ (2 ^ k - 1 : ℕ) * (1 + z) ≤ 2 := by
  have hsmall := scaled_error_le_quarter J d k hk hd z hz hzJ
  exact ⟨hsmall, power_bounds_of_scaled_error k z hz hsmall⟩

-- Exact zero-error case: no hypotheses on J, d, or k.
theorem zero_error_exact
    (k : ℕ) (z : ℝ) (hz : z = 0) :
    (2 : ℝ) ^ k * z = 0 ∧
    (1 - z) ^ (2 ^ k - 1 : ℕ) = 1 ∧
    (1 + z) ^ (2 ^ k - 1 : ℕ) * (1 + z) = 1 := by
  simp [hz]

end CVP.BilinearError
