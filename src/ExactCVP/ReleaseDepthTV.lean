import ExactCVP.ReleaseDepthGrowth

/-!
# Total variation after the finite trial cap

The cubic error exponent pays for the trial count, the polynomial factor,
the final padding and four more bits. The comparison of exponents is
entirely in the naturals, including the subtraction in the trial count.
-/

namespace CVPRelease.Depth

open CVP.Parameters Filter

variable {a b t w n m d k : ℕ} {C K P : ℝ}

/-- A dyadic error with exponent `a` after `2^t` trials and a multiplier
of at most `2^b`. The final four bits give the factor of sixteen. -/
theorem tv_le_of_bits (hP : P ≤ (2 : ℝ) ^ b) (ha : t + b + w + 4 ≤ a) :
    (2 : ℝ) ^ t * P * ((2 : ℝ) ^ a)⁻¹ ≤ ((2 : ℝ) ^ w)⁻¹ / 16 := by
  rw [← div_eq_mul_inv, ← one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP
    (by positivity : 0 ≤ (2 : ℝ) ^ t)) (by positivity : 0 ≤ (2 : ℝ) ^ w * 16)).trans ?_
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The exact count exponent with five copies of the padding, one of which
is reserved for the output error. No lower bound on the projected rank
relative to the reduction is needed. -/
theorem cubic_bits (hn : 4 ≤ n) (hm : m ≤ n) (hw : w ≤ n) (hk : k ≤ n) (d : ℕ) :
    m - d + 4 * w + n * (k + 1) + w + 4 ≤ n ^ 3 := by
  have h : n * (n + 1) + 6 * n + 4 ≤ n ^ 3 := by
    nlinarith [Nat.mul_le_mul_left (n ^ 2) hn, Nat.mul_le_mul_left n hn]
  have := Nat.mul_le_mul_left n (Nat.add_le_add_right hk 1)
  omega

/-- A real exponent bounded by a natural degree suffices. Neither the
coefficient nor the exponent requires a sign condition. -/
theorem polynomial_le_pow (hC : C ≤ (n : ℝ) + 1) (hK : K ≤ (k : ℝ)) :
    C * ((n : ℝ) + 1) ^ K ≤ (2 : ℝ) ^ (n * (k + 1)) := by
  have h : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (show n + 1 ≤ 2 ^ n from Nat.lt_two_pow_self)
  calc
    _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (k : ℝ) :=
      mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le (by simp) hK)
        (by positivity) (by positivity)
    _ = ((n : ℝ) + 1) ^ (k + 1) := by rw [Real.rpow_natCast, pow_succ']
    _ ≤ ((2 : ℝ) ^ n) ^ (k + 1) := pow_le_pow_left₀ (by positivity) h _
    _ = _ := (pow_mul _ _ _).symm

/-- A pointwise TV estimate for any real multiplier with the indicated
upper bound. The upper bound is allowed to be larger than a polynomial. -/
theorem tv_le_of_multiplier (hn : 4 ≤ n) (hm : m ≤ n) (d : ℕ)
    (hP : P ≤ (2 : ℝ) ^ (n * (n + 1))) :
    (2 : ℝ) ^ (m - d + 4 * padding n) * P * (2 : ℝ) ^ (-((n : ℝ) ^ 3)) ≤
      (2 : ℝ) ^ (-(padding n : ℝ)) / 16 := by
  rw [← Nat.cast_pow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  exact tv_le_of_bits hP (cubic_bits hn hm (padding_le_rank n) le_rfl d)

/-- An explicit sufficient rank bound for arbitrary fixed real scalars. -/
theorem tv_le_real_degree (hn : 4 ≤ n) (hm : m ≤ n) (d : ℕ)
    (hC : C ≤ (n : ℝ) + 1) (hK : K ≤ (n : ℝ)) :
    (2 : ℝ) ^ (m - d + 4 * padding n) * (C * ((n : ℝ) + 1) ^ K) *
      (2 : ℝ) ^ (-((n : ℝ) ^ 3)) ≤ (2 : ℝ) ^ (-(padding n : ℝ)) / 16 :=
  tv_le_of_multiplier hn hm d (polynomial_le_pow hC hK)

/-- The usual natural-degree polynomial version of the pointwise bound. -/
theorem tv_le (hn : 4 ≤ n) (hm : m ≤ n) (d : ℕ)
    (hC : C ≤ (n : ℝ) + 1) (hk : k ≤ n) :
    (2 : ℝ) ^ (m - d + 4 * padding n) * (C * ((n : ℝ) + 1) ^ k) *
      (2 : ℝ) ^ (-((n : ℝ) ^ 3)) ≤ (2 : ℝ) ^ (-(padding n : ℝ)) / 16 := by
  simpa only [Real.rpow_natCast] using
    tv_le_real_degree hn hm d hC (Nat.cast_le.mpr hk : (k : ℝ) ≤ n)

/-- The threshold depends only on the fixed coefficient and exponent. -/
theorem eventually_tv_le_real_degree (C K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, ∀ d : ℕ,
      (2 : ℝ) ^ (m - d + 4 * padding n) * (C * ((n : ℝ) + 1) ^ K) *
        (2 : ℝ) ^ (-((n : ℝ) ^ 3)) ≤ (2 : ℝ) ^ (-(padding n : ℝ)) / 16 := by
  filter_upwards [eventually_ge_atTop 4,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max C K))] with n hn h m hm d
  obtain ⟨hC, hK⟩ := max_le_iff.mp h
  exact tv_le_real_degree hn hm d (hC.trans (le_add_of_nonneg_right zero_le_one)) hK

/-- Simultaneous TV estimate for every projected rank and every reduction. -/
theorem eventually_tv_le (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, ∀ d : ℕ,
      (2 : ℝ) ^ (m - d + 4 * padding n) * (C * ((n : ℝ) + 1) ^ k) *
        (2 : ℝ) ^ (-((n : ℝ) ^ 3)) ≤ (2 : ℝ) ^ (-(padding n : ℝ)) / 16 := by
  simpa only [Real.rpow_natCast] using eventually_tv_le_real_degree C k

/-- The multiplier may depend on the instance and on the reduction. Only
the constants in its polynomial upper bound are fixed before the cutoff. -/
theorem eventually_tv_le_of_poly_bound (C K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, ∀ d T : ℕ, T = 2 ^ (m - d + 4 * padding n) →
      ∀ P : ℝ, P ≤ C * ((n : ℝ) + 1) ^ K →
        (T : ℝ) * P * (2 : ℝ) ^ (-((n : ℝ) ^ 3)) ≤ (2 : ℝ) ^ (-(padding n : ℝ)) / 16 := by
  filter_upwards [eventually_tv_le_real_degree C K] with n hn m hm d T hT P hP
  subst T
  rw [Nat.cast_pow, Nat.cast_ofNat]
  refine le_trans ?_ (hn m hm d)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by positivity)) (by positivity)

/-- Version for the actual natural trial count and reciprocal natural powers. -/
theorem eventually_tv_le_count (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, ∀ d T : ℕ, T = 2 ^ (m - d + 4 * padding n) →
      (T : ℝ) * (C * ((n : ℝ) + 1) ^ k) * ((2 : ℝ) ^ (n ^ 3))⁻¹ ≤
        ((2 : ℝ) ^ padding n)⁻¹ / 16 := by
  filter_upwards [eventually_tv_le C k] with n hn m hm d T hT
  subst T
  have h := hn m hm d
  rw [← Nat.cast_pow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast] at h
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

end CVPRelease.Depth
