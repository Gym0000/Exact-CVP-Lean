import ExactCVP.ReleaseScalarBoundsWindow

/-!
# Exact fractions for shifted Gaussian exponents

With center numerator C and denominator D, both squared distances share
denominator D². Subtract the two integer squares before dividing by q.
The certificates bound the unreduced integers as well as the canonical
numerator and denominator of every rational in the GDD expression.
-/

namespace CVPRelease.ScalarBounds

open GDD.Sampling

def offsetNum (c : ℚ) (k : ℤ) : ℤ := k * c.den - c.num

def squareNum (c : ℚ) (k : ℤ) : ℤ :=
  let t := offsetNum c k
  t * t

def squareDen (c : ℚ) : ℤ := (c.den : ℤ) * c.den

def gapNum (c : ℚ) (k : ℤ) : ℤ := squareNum c k - squareNum c (nearest c)

def exponentNum (q c : ℚ) (k : ℤ) : ℤ := gapNum c k * q.den

def exponentDen (q c : ℚ) : ℤ := squareDen c * q.num

theorem squareDen_pos (c : ℚ) : 0 < squareDen c :=
  mul_pos (by exact_mod_cast c.den_pos) (by exact_mod_cast c.den_pos)

theorem exponentDen_pos {q : ℚ} (hq : 0 < q) (c : ℚ) : 0 < exponentDen q c :=
  mul_pos (squareDen_pos c) (Rat.num_pos.mpr hq)

theorem offset_eq (c : ℚ) (k : ℤ) : (k : ℚ) - c = (offsetNum c k : ℚ) / c.den := by
  have hd : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_ne_zero
  rw [offsetNum]
  push_cast
  rw [sub_div, mul_div_cancel_right₀ _ hd, Rat.num_div_den]

theorem square_eq (c : ℚ) (k : ℤ) :
    ((k : ℚ) - c) ^ 2 = (squareNum c k : ℚ) / squareDen c := by
  rw [offset_eq, div_pow, squareNum, squareDen]
  push_cast
  rw [sq, sq]

theorem gap_eq (c : ℚ) (k : ℤ) :
    ((k : ℚ) - c) ^ 2 - (((ScalarDomain.shifted c).mode : ℚ) - c) ^ 2 =
      (gapNum c k : ℚ) / squareDen c := by
  rw [square_eq, square_eq, gapNum, nearest_eq, Int.cast_sub, sub_div]

theorem scalarRelativeExponent_eq (q c : ℚ) (k : ℤ) :
    scalarRelativeExponent (.shifted c) q k = (exponentNum q c k : ℚ) / exponentDen q c := by
  rw [scalarRelativeExponent, ScalarDomain.center, gap_eq, exponentNum, exponentDen]
  push_cast
  rw [← div_div_div_eq, Rat.num_div_den]

theorem exponent_mode (q c : ℚ) :
    scalarRelativeExponent (.shifted c) q (ScalarDomain.shifted c).mode = 0 := by
  rw [scalarRelativeExponent, sub_self, zero_div]

theorem gapNum_nonneg (c : ℚ) (k : ℤ) : 0 ≤ gapNum c k := by
  have h := scalarRelativeExponent_nonneg (.shifted c) (show (0 : ℚ) < 1 by decide)
    (k := k) trivial
  rw [scalarRelativeExponent, ScalarDomain.center, div_one, gap_eq] at h
  have hd : (0 : ℚ) < squareDen c := by exact_mod_cast squareDen_pos c
  have hh := (le_div_iff₀ hd).mp h
  rw [zero_mul] at hh
  exact_mod_cast hh

theorem exponentNum_nonneg (q c : ℚ) (k : ℤ) : 0 ≤ exponentNum q c k :=
  mul_nonneg (gapNum_nonneg c k) (by positivity)

theorem offset_abs {c : ℚ} {b T : ℕ} {k : ℤ} (hk : k ∈ scalarWindow (.shifted c) b T) :
    |(k : ℚ) - c| ≤ scalarRadius b T := by
  have hl := Int.ceil_le.mp hk.2.1
  have hu := Int.le_floor.mp hk.2.2
  rw [ScalarDomain.center] at hl hu
  rw [abs_le]
  constructor <;> linarith

theorem offsetNum_abs {c : ℚ} {b T : ℕ} {k : ℤ} (hk : k ∈ scalarWindow (.shifted c) b T) :
    (offsetNum c k).natAbs ≤ scalarRadius b T * c.den := by
  have h := offset_abs hk
  have hd : (0 : ℚ) < c.den := by exact_mod_cast c.den_pos
  rw [offset_eq, abs_div, abs_of_pos hd, div_le_iff₀ hd, ← Int.cast_abs, Int.abs_eq_natAbs] at h
  exact_mod_cast h

/-- The exponent value can be large for small q. Its magnitude is bounded
using the input denominator, without a lower-bound hypothesis on the width. -/
theorem exponent_range {q c : ℚ} {b T : ℕ} {k : ℤ} (hq : 0 < q)
    (hk : k ∈ scalarWindow (.shifted c) b T) :
    0 ≤ scalarRelativeExponent (.shifted c) q k ∧
      scalarRelativeExponent (.shifted c) q k ≤ (scalarRadius b T : ℚ) ^ 2 * q.den := by
  refine ⟨scalarRelativeExponent_nonneg _ hq hk.1, ?_⟩
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hn : (1 : ℚ) ≤ q.den * q := by
    calc
      _ ≤ (q.num : ℚ) := by exact_mod_cast (show 1 ≤ q.num from Rat.num_pos.mpr hq)
      _ = _ := by
        conv_rhs => rhs; rw [← Rat.num_div_den q]
        rw [mul_div_cancel₀ _ hd]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (offset_abs hk) 2
  rw [sq_abs] at hsq
  rw [scalarRelativeExponent, ScalarDomain.center, div_le_iff₀ hq, mul_assoc]
  exact (sub_le_self _ (sq_nonneg _)).trans
    (hsq.trans (le_mul_of_one_le_right (sq_nonneg _) hn))

/-- A positive-denominator representation with separate magnitude budgets
for the two integers, measured before cancellation. -/
structure FractionSpec (x : ℚ) (n d : ℤ) (a b : ℕ) : Prop where
  pos : 0 < d
  value : x = (n : ℚ) / d
  num : n.natAbs.size ≤ a
  den : d.natAbs.size ≤ b

theorem FractionSpec.reduced {x : ℚ} {n d : ℤ} {a b : ℕ} (h : FractionSpec x n d a b) :
    x.num.natAbs.size ≤ a ∧ x.den.size ≤ b := by
  obtain ⟨hn, hd⟩ := fraction_magnitudes h.pos.ne' h.value
  exact ⟨(Nat.size_le_size hn).trans h.num, (Nat.size_le_size hd).trans h.den⟩

theorem FractionSpec.signed {x : ℚ} {n d : ℤ} {a b : ℕ} (h : FractionSpec x n d a b) :
    signedBits n ≤ a + 1 ∧ signedBits x.num ≤ a + 1 ∧ x.den.size ≤ b := by
  rw [signedBits_eq, signedBits_eq]
  exact ⟨Nat.succ_le_succ h.num, Nat.succ_le_succ h.reduced.1, h.reduced.2⟩

theorem FractionSpec.width {x : ℚ} {n d : ℤ} {a b : ℕ} (h : FractionSpec x n d a b) (hle : b ≤ a) :
    ratBits x ≤ a :=
  ratBits_le.mpr ⟨h.reduced.1, h.reduced.2.trans hle⟩

theorem offset_product_size {c : ℚ} {k : ℤ} {w v : ℕ} (hc : ratBits c ≤ w)
    (hk : k.natAbs.size ≤ v) : (k * (c.den : ℤ)).natAbs.size ≤ v + w := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact size_mul hk (ratBits_le.mp hc).2

theorem offset_spec {c : ℚ} {k : ℤ} {w v : ℕ} (hc : ratBits c ≤ w) (hk : k.natAbs.size ≤ v) :
    FractionSpec ((k : ℚ) - c) (offsetNum c k) c.den (v + w + 1) w := by
  refine ⟨by exact_mod_cast c.den_pos, ?_, ?_, ?_⟩
  · rw [Int.cast_natCast, offset_eq]
  · exact size_sub_int (offset_product_size hc hk) ((ratBits_le.mp hc).1.trans (by omega))
  · rw [Int.natAbs_natCast]
    exact (ratBits_le.mp hc).2

theorem square_spec {c : ℚ} {k : ℤ} {w a : ℕ}
    (h : FractionSpec ((k : ℚ) - c) (offsetNum c k) c.den a w) :
    FractionSpec (((k : ℚ) - c) ^ 2) (squareNum c k) (squareDen c) (2 * a) (2 * w) := by
  refine ⟨squareDen_pos _, square_eq _ _, ?_, ?_⟩
  · simp only [squareNum, Int.natAbs_mul, two_mul]
    exact size_mul h.num h.num
  · rw [squareDen, Int.natAbs_mul, two_mul]
    exact size_mul h.den h.den

theorem gap_spec {c : ℚ} {k : ℤ} {a b : ℕ}
    (h : FractionSpec (((k : ℚ) - c) ^ 2) (squareNum c k) (squareDen c) a b) :
    FractionSpec (((k : ℚ) - c) ^ 2 - (((ScalarDomain.shifted c).mode : ℚ) - c) ^ 2)
      (gapNum c k) (squareDen c) a b := by
  refine ⟨h.pos, gap_eq _ _, (Nat.size_le_size ?_).trans h.num, h.den⟩
  have hl := gapNum_nonneg c k
  have hu : gapNum c k ≤ squareNum c k :=
    sub_le_self _ (mul_self_nonneg (offsetNum c (nearest c)))
  omega

theorem exponent_spec {q c : ℚ} {k : ℤ} {w a b : ℕ} (hq : 0 < q) (hw : ratBits q ≤ w)
    (h : FractionSpec (((k : ℚ) - c) ^ 2 - (((ScalarDomain.shifted c).mode : ℚ) - c) ^ 2)
      (gapNum c k) (squareDen c) a b) :
    FractionSpec (scalarRelativeExponent (.shifted c) q k) (exponentNum q c k)
      (exponentDen q c) (a + w) (b + w) := by
  refine ⟨exponentDen_pos hq _, scalarRelativeExponent_eq _ _ _, ?_, ?_⟩
  · rw [exponentNum, Int.natAbs_mul, Int.natAbs_natCast]
    exact size_mul h.num (ratBits_le.mp hw).2
  · rw [exponentDen, Int.natAbs_mul]
    exact size_mul h.den (ratBits_le.mp hw).1

end CVPRelease.ScalarBounds
