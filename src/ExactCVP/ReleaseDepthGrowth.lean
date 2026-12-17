import ExactCVP.ReleaseDepthArithmetic

/-!
# Dimension bounds for all depths and scheduled reductions

We use the original rank for both the padding and the maximum depth. It
suffices to compare the largest depth to the smallest scheduled reduction.
The bounds even include depths below four.
-/

namespace CVPRelease.Depth

open CVP.Parameters Filter Asymptotics

variable {c : Schedule} {ρ δ : ℝ} {n d J K : ℕ}

/-- The unrounded padding is a lower bound at every rank, including zero. -/
theorem div_ell_le_padding (n : ℕ) : (n : ℝ) / ell n ≤ padding n := by
  rw [padding_eq]
  exact Nat.le_ceil _

theorem rank_le_padding_mul_ell (n : ℕ) : n ≤ padding n * ell n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact Nat.zero_le _
  have he : (0 : ℝ) < ell n := by exact_mod_cast ell_pos hn
  exact_mod_cast (div_le_iff₀ he).mp (div_ell_le_padding n)

/-- The rounded padding never exceeds the original rank. -/
theorem padding_le_rank (n : ℕ) : padding n ≤ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rfl
  rw [padding, ite_eq_right hn.ne']
  have := Nat.div_le_self (n - 1) (ell n)
  omega

theorem tendsto_ell : Tendsto ell atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (2 ^ k : ℕ)] with n hn
  rw [← Nat.clog_pow 2 k (by decide)]
  exact Nat.clog_mono_right 2 (by omega)

/-- Convert a sublinear real estimate into an eventual natural inequality. -/
theorem eventually_le_rank_of_small {f : ℕ → ℕ}
    (hf : (fun n => (f n : ℝ)) =o[atTop] (fun n => (n : ℝ))) :
    ∀ᶠ n in atTop, f n ≤ n := by
  filter_upwards [hf.bound zero_lt_one] with n hn
  simpa only [Real.norm_eq_abs, Nat.abs_cast, one_mul, Nat.cast_le] using hn

/-- To fit in the rounded padding, it suffices to be sublinear after
multiplication by the original logarithmic factor. -/
theorem eventually_le_padding_of_small {f : ℕ → ℕ}
    (hf : (fun n => ((f n * ell n : ℕ) : ℝ)) =o[atTop] (fun n => (n : ℝ))) :
    ∀ᶠ n in atTop, f n ≤ padding n := by
  filter_upwards [eventually_gt_atTop 0,
    eventually_le_rank_of_small (f := fun n => f n * ell n) hf] with n hn h
  exact Nat.le_of_mul_le_mul_right (h.trans (rank_le_padding_mul_ell n)) (ell_pos hn)

/-- Every fixed multiple of every fixed power of `ell` fits in the padding. -/
theorem eventually_mul_ell_pow_le_padding (a k : ℕ) :
    ∀ᶠ n in atTop, a * ell n ^ k ≤ padding n := by
  apply eventually_le_padding_of_small
  refine ((ell_pow_small (k + 1)).const_mul_left (a : ℝ)).congr_left fun n => ?_
  simp only [Nat.cast_mul, Nat.cast_pow, pow_succ, mul_assoc]

theorem tendsto_padding : Tendsto padding atTop atTop := by
  apply tendsto_atTop.2
  intro a
  simpa only [pow_zero, mul_one] using eventually_mul_ell_pow_le_padding a 0

/-- All three floors in the cold reduction are accounted for by `cold_eq`.
The constant cutoff is fixed before taking the limit. -/
theorem eventually_le_cold_of_small (hc : Fits c ρ δ) {f : ℕ → ℕ}
    (hf : (fun n => (f n : ℝ)) =o[atTop] (fun n => (n : ℝ))) :
    ∀ᶠ n in atTop, f n ≤ cold c n := by
  have h := eventually_le_rank_of_small (f := fun n => f n * cutoff c)
    (by simpa only [Nat.cast_mul, mul_comm (cutoff c : ℝ)] using
      hf.const_mul_left (cutoff c : ℝ))
  filter_upwards [h] with n hn
  rw [cold_eq]
  exact (Nat.le_div_iff_mul_le hc.cutoff_pos).mpr hn

theorem eventually_maxDepth_le_cold (hc : Fits c ρ δ) :
    ∀ᶠ n in atTop, 8 * (maxDepth n + 1) ≤ cold c n := by
  apply eventually_le_cold_of_small hc
  have h := ((ell_pow_small 4).const_mul_left 192).add ((ell_pow_small 0).const_mul_left 8)
  refine h.congr_left fun n => ?_
  simp only [maxDepth, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- Multiplication by `ell` raises the largest power in the comparison
from eight to nine. Each term is still sublinear in the original rank. -/
theorem eventually_maxDepth_bits :
    ∀ᶠ n in atTop, (2 * maxDepth n + 1) * maxDepth n + 4 ≤ padding n := by
  apply eventually_le_padding_of_small
  have h := (((ell_pow_small 9).const_mul_left 1152).add
    ((ell_pow_small 5).const_mul_left 24)).add ((ell_pow_small 1).const_mul_left 4)
  refine h.congr_left fun n => ?_
  simp only [maxDepth, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- Monotonicity of the exponent cost, including the four spare bits. -/
theorem depth_bits_mono (h : J ≤ K) :
    (2 * J + 1) * J + 4 ≤ (2 * K + 1) * K + 4 :=
  Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 1) h) 4

theorem cold_le_scheduled (hd : d = hot c n ∨ d = labels c n ∨ d = cold c n) :
    cold c n ≤ d := by
  have h₁ : cold c n ≤ labels c n := Nat.div_le_self _ _
  have h₂ : labels c n ≤ hot c n := Nat.div_le_self _ _
  rcases hd with rfl | rfl | rfl
  · exact h₁.trans h₂
  · exact h₁
  · exact le_rfl

theorem eventually_depth_bits :
    ∀ᶠ n in atTop, ∀ J ≤ maxDepth n, (2 * J + 1) * J + 4 ≤ padding n := by
  filter_upwards [eventually_maxDepth_bits] with n hn J hJ
  exact (depth_bits_mono hJ).trans hn

theorem eventually_depth_le_reduction (hc : Fits c ρ δ) :
    ∀ᶠ n in atTop, ∀ J ≤ maxDepth n, ∀ d ≥ cold c n, 8 * (J + 1) ≤ d := by
  filter_upwards [eventually_maxDepth_le_cold hc] with n hn J hJ d hd
  exact (Nat.mul_le_mul_left 8 (Nat.add_le_add_right hJ 1)).trans (hn.trans hd)

theorem eventually_four_mul_pow_le (hc : Fits c ρ δ) :
    ∀ᶠ n in atTop, ∀ J ≤ maxDepth n, ∀ d ≥ cold c n, 4 * 4 ^ J ≤ (2 : ℕ) ^ d := by
  filter_upwards [eventually_depth_le_reduction hc] with n hn J hJ d hd
  exact four_mul_pow_le (hn J hJ d hd)

/-- The rate bound is simultaneous in the projected rank, reduction and rate. -/
theorem eventually_rate_le :
    ∀ᶠ n in atTop, ∀ J ≤ maxDepth n, ∀ M : ℕ, M = 4 ^ J →
      ∀ (m d : ℕ) (r : ℝ), 0 ≤ r → r ≤ (2 : ℝ) ^ (m - d + 1) / M →
        (2 * (M : ℝ)) ^ J * r ≤ (2 : ℝ) ^ (m - d + padding n) := by
  filter_upwards [eventually_depth_bits] with n hn J hJ M hM m d r _ hr
  exact rate_le hM (hn J hJ) hr

theorem eventually_weight_le :
    ∀ᶠ n in atTop, ∀ J ≤ maxDepth n, ∀ M : ℕ, M = 4 ^ J →
      ∀ W : ℝ, 0 < W → W ≤ (2 : ℝ) ^ ((padding n : ℝ) / 2) →
        2 * (M : ℝ) * W ≤ (2 : ℝ) ^ padding n := by
  filter_upwards [eventually_depth_bits] with n hn J hJ M hM W _ hW
  exact weight_le hM (hn J hJ) hW

end CVPRelease.Depth
