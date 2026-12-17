import GDD.Sampling.ScalarTheta
import Mathlib.Tactic

/-!
# Large-width estimates for shifted scalar Gaussian normalizers

The upstream theorem `GDD.Sampling.scalarTheta_relative_error` bounds the reciprocal
tail from `GDD.Sampling.abs_scalarTheta_div_sub_one_le` by a geometric series. At
parameter `2 ^ (n ^ 3)` it gives error at most `1 / (3 * 2 ^ (n ^ 3))` and its
width threshold is at most `n ^ 2`.

For products we first bound the error by twice the sum of the individual errors.
This gives a bound proportional to the number of factors, even for the empty set.
-/

namespace CVPRelease.Theta

open GDD.Sampling
open scoped Real

/-- Quadratic width suffices for the upstream estimate at parameter `2 ^ (n ^ 3)`. -/
theorem scalarWidthThreshold_two_pow_le_sq {n : ℕ} (hn : 4 ≤ n) :
    scalarWidthThreshold (2 ^ (n ^ 3)) ≤ (n : ℝ) ^ 2 := by
  have hn₄ : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by linarith
  have hcube : (3 : ℝ) ≤ (n : ℝ) ^ 3 :=
    le_trans (by linarith : (3 : ℝ) ≤ n) (le_self_pow₀ hn₁ (by decide : 3 ≠ 0))
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [scalarWidthThreshold_eq, Real.sqrt_le_iff, div_le_iff₀ Real.pi_pos]
  refine ⟨sq_nonneg _, ?_⟩
  push_cast
  calc
    Real.log (8 * (2 : ℝ) ^ (n ^ 3)) = ((n : ℝ) ^ 3 + 3) * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add, Real.log_pow]
      push_cast
      ring
    _ ≤ (n : ℝ) ^ 3 + 3 := mul_le_of_le_one_right (by positivity) hlog
    _ ≤ (n : ℝ) ^ 3 * 2 := by linarith
    _ ≤ ((n : ℝ) ^ 2) ^ 2 * π := by
      rw [← pow_mul]
      exact mul_le_mul (pow_le_pow_right₀ hn₁ (by decide : 3 ≤ 2 * 2)) Real.two_le_pi
        (by norm_num) (by positivity)

/-- At quadratic width the relative error is at most `2^(-n³)`, uniformly in the center. -/
theorem abs_scalarTheta_div_sub_one_le_half_pow {n : ℕ} (hn : 4 ≤ n)
    {s : ℝ} (hs : (n : ℝ) ^ 2 ≤ s) (c : ℝ) :
    |scalarTheta s c / s - 1| ≤ (1 / 2 : ℝ) ^ (n ^ 3) := by
  have hn₀ : 0 < n := by omega
  have hs₀ : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hwide := (scalarWidthThreshold_two_pow_le_sq hn).trans hs
  refine (scalarTheta_relative_error (by positivity) hs₀ hwide c).trans ?_
  rw [one_div_pow]
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity)
    (by norm_num))

/-- The target product error is strictly less than one, so the lower bound is positive. -/
theorem two_mul_half_pow_cube_lt_one {n : ℕ} (hn : 4 ≤ n) :
    2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n ^ 3) < 1 := by
  have hsq : 2 ≤ n ^ 2 := le_trans (by omega : 2 ≤ n)
    (le_self_pow₀ (by omega : 1 ≤ n) (by decide : 2 ≠ 0))
  have h : 2 * n < 2 ^ (n ^ 3) := calc
    2 * n ≤ n ^ 2 * n := Nat.mul_le_mul_right n hsq
    _ = n ^ 3 := (pow_succ n 2).symm
    _ < 2 ^ (n ^ 3) := Nat.lt_two_pow_self
  rw [one_div_pow, ← mul_div_assoc, mul_one, div_lt_one (by positivity)]
  exact_mod_cast h

variable {ι : Type*}

/-- If the sum of the individual absolute errors is at most one half, then
the product differs from one by at most twice that sum. -/
theorem abs_prod_sub_one_le_two_mul_sum (t : Finset ι) (f : ι → ℝ)
    (hsmall : 2 * ∑ i ∈ t, |f i - 1| ≤ 1) :
    |(∏ i ∈ t, f i) - 1| ≤ 2 * ∑ i ∈ t, |f i - 1| := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi] at hsmall ⊢
    have ht : 2 * ∑ j ∈ t, |f j - 1| ≤ 1 := by linarith [abs_nonneg (f i - 1)]
    have hprev := ih ht
    -- The previous product satisfies |P - 1| ≤ 1, hence |P| ≤ 2.
    have htwo : |∏ j ∈ t, f j| ≤ 2 := by
      obtain ⟨hl, hu⟩ := abs_le.mp (hprev.trans ht)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Finset.prod_insert hi]
    refine (abs_sub_le _ (∏ j ∈ t, f j) _).trans ?_
    rw [← sub_one_mul, abs_mul, mul_add, mul_comm 2 |f i - 1|]
    exact add_le_add (mul_le_mul_of_nonneg_left htwo (abs_nonneg _)) hprev

/-- The error scales with the actual number of factors, including when the set is empty.
Only widths indexed by `t` are constrained. -/
theorem abs_prod_scalarTheta_div_sub_one_le_card {n : ℕ} (hn : 4 ≤ n)
    (t : Finset ι) (ht : t.card ≤ n) {s : ι → ℝ}
    (hs : ∀ i ∈ t, (n : ℝ) ^ 2 ≤ s i) (c : ι → ℝ) :
    |(∏ i ∈ t, scalarTheta (s i) (c i) / s i) - 1| ≤
      2 * (t.card : ℝ) * (1 / 2 : ℝ) ^ (n ^ 3) := by
  let f (i : ι) := scalarTheta (s i) (c i) / s i
  have hf (i : ι) (hi : i ∈ t) : |f i - 1| ≤ (1 / 2 : ℝ) ^ (n ^ 3) :=
    abs_scalarTheta_div_sub_one_le_half_pow hn (hs i hi) (c i)
  have hsum : 2 * ∑ i ∈ t, |f i - 1| ≤ 2 * (t.card : ℝ) * (1 / 2 : ℝ) ^ (n ^ 3) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simpa only [nsmul_eq_mul] using t.sum_le_card_nsmul (fun i ↦ |f i - 1|) _ hf
  have hsmall : 2 * ∑ i ∈ t, |f i - 1| ≤ 1 := by
    refine hsum.trans (le_trans ?_ (two_mul_half_pow_cube_lt_one hn).le)
    gcongr
  exact (abs_prod_sub_one_le_two_mul_sum t f hsmall).trans hsum

/-- Uniform two-sided bounds for a product of at most `n` normalized masses. -/
theorem prod_scalarTheta_div_bounds {n : ℕ} (hn : 4 ≤ n)
    (t : Finset ι) (ht : t.card ≤ n) {s : ι → ℝ}
    (hs : ∀ i ∈ t, (n : ℝ) ^ 2 ≤ s i) (c : ι → ℝ) :
    1 - 2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n ^ 3) ≤
        (∏ i ∈ t, scalarTheta (s i) (c i) / s i) ∧
      (∏ i ∈ t, scalarTheta (s i) (c i) / s i) ≤
        1 + 2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n ^ 3) := by
  have h := abs_prod_scalarTheta_div_sub_one_le_card hn t ht hs c
  have h' : |(∏ i ∈ t, scalarTheta (s i) (c i) / s i) - 1| ≤
      2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n ^ 3) := h.trans (by gcongr)
  obtain ⟨hu, hl⟩ := abs_sub_le_iff.mp h'
  exact ⟨sub_le_comm.mp hl, sub_le_iff_le_add'.mp hu⟩

/-- Bounds on the unnormalized product, relative to the product of the widths. -/
theorem prod_scalarTheta_bounds {n : ℕ} (hn : 4 ≤ n)
    (t : Finset ι) (ht : t.card ≤ n) {s : ι → ℝ}
    (hs : ∀ i ∈ t, (n : ℝ) ^ 2 ≤ s i) (c : ι → ℝ) :
    (1 - 2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n ^ 3)) * (∏ i ∈ t, s i) ≤
        (∏ i ∈ t, scalarTheta (s i) (c i)) ∧
      (∏ i ∈ t, scalarTheta (s i) (c i)) ≤
        (1 + 2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n ^ 3)) * (∏ i ∈ t, s i) := by
  have hn₀ : 0 < n := by omega
  have hpos : 0 < ∏ i ∈ t, s i :=
    Finset.prod_pos fun i hi ↦ lt_of_lt_of_le (by positivity) (hs i hi)
  have h := prod_scalarTheta_div_bounds hn t ht hs c
  rw [Finset.prod_div_distrib] at h
  exact ⟨(le_div_iff₀ hpos).mp h.1, (div_le_iff₀ hpos).mp h.2⟩

/-- The empty product is exactly one without any hypotheses on widths or dimension. -/
theorem prod_scalarTheta_div_empty (s c : ι → ℝ) :
    (∏ i ∈ (∅ : Finset ι), scalarTheta (s i) (c i) / s i) = 1 :=
  Finset.prod_empty

end CVPRelease.Theta
