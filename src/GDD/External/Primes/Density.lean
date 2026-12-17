module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat
import CvprLinfty.Layered.Proofs.WeakPrimeDensity

namespace GDD.External.Primes

private theorem log_le_sqrt_bound (Y : ℕ) (hY : 32768 ≤ Y) :
    Real.log (2 * (Y : ℝ)) ≤ (Real.log 4 / 24) * Real.sqrt (2 * (Y : ℝ)) := by
  let t := Real.sqrt (2 * (Y : ℝ))
  have ht : 256 ≤ t := by
    apply (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 256) (by positivity)).mpr
    have hY' : (32768 : ℝ) ≤ Y := by exact_mod_cast hY
    linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hlog4 : 1 ≤ Real.log 4 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num at h ⊢
    linarith
  have hlog256 : Real.log (256 : ℝ) = 4 * Real.log 4 := by
    rw [show (256 : ℝ) = 4 ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlogt := Real.log_le_sub_one_of_pos (show 0 < t / 256 by positivity)
  rw [Real.log_div ht_pos.ne' (by norm_num), hlog256] at hlogt
  have hconstant : 4 * Real.log 4 ≤ (Real.log 4 / 64) * t := by
    calc
      _ = (Real.log 4 / 64) * 256 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
  have hlinear : t / 256 ≤ (Real.log 4 / 192) * t := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
  have hsq : t ^ 2 = 2 * (Y : ℝ) := Real.sq_sqrt (by positivity)
  change Real.log (2 * (Y : ℝ)) ≤ (Real.log 4 / 24) * t
  rw [← hsq, Real.log_pow]
  linarith

/-- Dyadic prime density with the absolute constant `Real.log 4 / 12` from the linfty
central-binomial bound. The absolute threshold `32768` ensures its square-root hypothesis
by the logarithm estimate above. The denominator is the natural logarithm of `2 * Y`. -/
public theorem prime_density_explicit (Y : ℕ) (hY : 32768 ≤ Y) :
    (Real.log 4 / 12) * Y / Real.log (2 * Y) ≤ ((Finset.Icc Y (2 * Y)).filter Nat.Prime).card := by
  have hY_pos : (0 : ℝ) < Y := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hmono : Real.log (Y : ℝ) ≤ Real.log (2 * (Y : ℝ)) :=
    Real.log_le_log hY_pos (by linarith)
  calc
    _ ≤ (Real.log 4 / 12) * Y / Real.log (Y : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hlog hmono
    _ ≤ _ := CvprLinfty.Layered.Proofs.PrimeDensity.dyadic_prime_count_lower Y (by omega)
      (log_le_sqrt_bound Y hY)

/-- The paper's closed dyadic prime-interval bound for all sufficiently large `Y`.
Both witnesses are absolute: `Real.log 4 / 12` and `32768`. -/
public theorem prime_density : ∃ c : ℝ, 0 < c ∧ ∃ Y₀ : ℕ, 2 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
    c * Y / Real.log (2 * Y) ≤ ((Finset.Icc Y (2 * Y)).filter Nat.Prime).card :=
  ⟨Real.log 4 / 12, by positivity, 32768, by norm_num, prime_density_explicit⟩

end GDD.External.Primes
