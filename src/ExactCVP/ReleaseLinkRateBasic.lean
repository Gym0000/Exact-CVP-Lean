import ExactCVP.ReleaseLink
import ExactCVP.ReleaseClear
import CVP.UniformRate
import Mathlib

/-!
# Uniform costs and address widths

The two size arguments are independent. We take a single fixed slack to
bound binary widths, then absorb the linear rank term at arbitrary slack.
-/

namespace CVPRelease.LinkRate

open CVP.Parameters LinftySVP.Algorithm

variable {f g : Cost} {r s : ℝ}

theorem const_rate (a : ℕ) : HasRate (fun _ _ => a) 0 :=
  HasRate.poly a 0 (by simp)

theorem mul_zero_rate (hf : HasRate f r) (hg : HasRate g 0) :
    HasRate (fun n L => f n L * g n L) r := by
  simpa only [add_zero] using hf.mul hg

theorem scale_rate (a : ℕ) (hf : HasRate f r) :
    HasRate (fun n L => a * f n L) r := by
  simpa only [zero_add] using (const_rate a).mul hf

theorem succ_rate (hr : 0 ≤ r) (hf : HasRate f r) :
    HasRate (fun n L => f n L + 1) r :=
  hf.add (constant_one.raise hr)

/-- Even at input length zero, an arbitrary positive rank slack pays for n. -/
theorem rank_rate : HasRate (fun n _ => n) 0 := by
  refine ⟨0, fun η hη => ?_⟩
  have hp : 0 < Real.log 2 * η := mul_pos (Real.log_pos (by norm_num)) hη
  obtain ⟨C, hc⟩ := exists_nat_gt (1 / (Real.log 2 * η))
  have pos : 0 < C := by exact_mod_cast (div_pos one_pos hp).trans hc
  have one := (div_lt_iff₀ hp).mp hc
  refine ⟨C, pos, fun n _ => ?_⟩
  rw [pow_zero, mul_one, zero_add, expTwo, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    (n : ℝ) ≤ (C * (Real.log 2 * η)) * n :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) one.le
    _ = C * (Real.log 2 * (η * n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Nat.cast_nonneg _)

theorem length_rate : HasRate (fun _ L => L) 0 :=
  HasRate.poly 1 1 (by simp)

/-- Turn a real rate inequality into an integer power of two. The strict
inequality also covers a fee that is itself an exact power of two. -/
theorem fee_lt_pow {v n L C D k : ℕ} {a : ℝ} (ha : a ≤ D)
    (hv : (v : ℝ) ≤ C * expTwo (a * n) * ((L : ℝ) + 1)^k) :
    v < 2^(C + D*n + L*k) := by
  have hpow : expTwo (a * n) ≤ (2 : ℝ)^(D*n) := by
    rw [← expTwo_nat, Nat.cast_mul]
    exact expTwo_le (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))
  have step : v ≤ C * 2^(D*n) * (L+1)^k := by
    have h := hv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) (by positivity))
    exact_mod_cast h
  rw [pow_add, pow_add, pow_mul 2 L k]
  exact step.trans_lt (Nat.mul_lt_mul_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity))
    (Nat.pow_le_pow_left (show L+1 ≤ 2^L from Nat.lt_two_pow_self) k) (by positivity))

/-- Only the upper bound on the exponent enters the width estimate.
The exponent may even be negative. -/
theorem addressBits_affine (hf : HasRate f r) :
    ∃ C D k : ℕ, ∀ n L, addressBits (f n L) ≤ C + D*n + L*k := by
  obtain ⟨k,h⟩ := hf
  obtain ⟨C,_,u⟩ := h 1 one_pos
  obtain ⟨D,hd⟩ := exists_nat_gt (r+1)
  exact ⟨C,D,k,fun n L => Nat.size_le.mpr (fee_lt_pow hd.le (u n L))⟩

theorem addressBits_linear (hf : HasRate f r) :
    ∃ C : ℕ, 0 < C ∧ ∀ n L, addressBits (f n L) ≤ C * (n+L+1) := by
  obtain ⟨a,b,k,h⟩ := addressBits_affine hf
  refine ⟨a+b+k+1, Nat.succ_pos _, fun n L => (h n L).trans ?_⟩
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_comm L k]
  have nb := Nat.mul_le_mul_right n (show b ≤ a+b+k+1 by omega)
  have lk := Nat.mul_le_mul_right L (show k ≤ a+b+k+1 by omega)
  omega

theorem addressBits_rate (hf : HasRate f r) :
    HasRate (fun n L => addressBits (f n L)) 0 := by
  obtain ⟨C,_,h⟩ := addressBits_linear hf
  exact (scale_rate C ((rank_rate.add length_rate).add constant_one)).mono h

end CVPRelease.LinkRate
