import ExactCVP.ReleaseIntegerReverse
import ExactCVP.ReleaseGaussRAM
import ExactCVP.ReleaseLeaf
import ExactCVP.ReleaseSuffix

/-!
# Integer inputs for a shifted categorical coin

Only the numerator and denominator fields of the three supplied rationals
enter the word arithmetic. The two products in the difference share a
positive denominator. Both signs of the original scores are allowed.
-/

namespace CVPRelease.IntegerTable

open ScalarBounds (ratBits ratBits_le signedBits)
open scoped Real

variable {u m Q : ℚ} {b w t : ℕ}

/-- Numerator of the difference, before multiplication by the scale denominator. -/
def gap (u m : ℚ) : ℤ := u.num * m.den - m.num * u.den

/-- Signed register 211, before any cancellation. -/
def exponentNum (u m Q : ℚ) : ℤ := gap u m * Q.den

/-- Signed register 212, before any cancellation. -/
def exponentDen (u m Q : ℚ) : ℤ := (u.den : ℤ) * m.den * Q.num

theorem gap_nonneg (h : m ≤ u) : 0 ≤ gap u m := by
  rw [Rat.le_iff] at h
  exact sub_nonneg.mpr h

theorem exponentNum_nonneg (h : m ≤ u) (Q : ℚ) : 0 ≤ exponentNum u m Q :=
  mul_nonneg (gap_nonneg h) (Int.natCast_nonneg _)

theorem exponentDen_pos (u m : ℚ) (hQ : 0 < Q) : 0 < exponentDen u m Q :=
  mul_pos (mul_pos (by exact_mod_cast u.den_pos) (by exact_mod_cast m.den_pos))
    (Rat.num_pos.mpr hQ)

/-- The fraction is never formed by the executable coin. -/
theorem exponent_eq (u m Q : ℚ) :
    (u - m) / Q = (exponentNum u m Q : ℚ) / exponentDen u m Q := by
  have hu : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have hm : (m.den : ℚ) ≠ 0 := by exact_mod_cast m.den_ne_zero
  unfold exponentNum exponentDen gap
  push_cast
  rw [← div_div_div_eq, mul_comm (m.num : ℚ) (u.den : ℚ), ← div_sub_div _ _ hu hm,
    Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]

/-- Products of two score words and the possible carry in their difference. -/
theorem gap_width (hu : ratBits u ≤ w) (hm : ratBits m ≤ w) :
    (u.num * (m.den : ℤ)).natAbs.size ≤ 2*w ∧
    (m.num * (u.den : ℤ)).natAbs.size ≤ 2*w ∧
    (gap u m).natAbs.size ≤ 2*w+1 := by
  obtain ⟨un, ud⟩ := ratBits_le.mp hu
  obtain ⟨mn, md⟩ := ratBits_le.mp hm
  rw [two_mul]
  have h₁ := ScalarBounds.offset_product_size hm un
  have h₂ := ScalarBounds.offset_product_size hu mn
  exact ⟨h₁, h₂, ScalarBounds.size_sub_int h₁ h₂⟩

/-- Separate budgets for the score fields and the scale fields. -/
theorem exponent_spec (hQ : 0 < Q) (hu : ratBits u ≤ w) (hm : ratBits m ≤ w)
    (ht : ratBits Q ≤ t) :
    ScalarBounds.FractionSpec ((u - m) / Q) (exponentNum u m Q) (exponentDen u m Q)
      (2*w+t+1) (2*w+t) := by
  refine ⟨exponentDen_pos _ _ hQ, exponent_eq .., ?_, ?_⟩
  · rw [exponentNum, Int.natAbs_mul, Int.natAbs_natCast, Nat.add_right_comm (2*w) t]
    exact ScalarBounds.size_mul (gap_width hu hm).2.2 (ratBits_le.mp ht).2
  · simp only [exponentDen, Int.natAbs_mul, Int.natAbs_natCast, two_mul]
    exact ScalarBounds.size_mul (ScalarBounds.size_mul (ratBits_le.mp hu).2
      (ratBits_le.mp hm).2) (ratBits_le.mp ht).1

theorem signed_width (hQ : 0 < Q) (hu : ratBits u ≤ w) (hm : ratBits m ≤ w)
    (ht : ratBits Q ≤ t) :
    signedBits (exponentNum u m Q) ≤ 2*w+t+2 ∧ signedBits (exponentDen u m Q) ≤ 2*w+t+1 := by
  have h := exponent_spec hQ hu hm ht
  rw [ScalarBounds.signedBits_eq, ScalarBounds.signedBits_eq]
  exact ⟨Nat.succ_le_succ h.num, Nat.succ_le_succ h.den⟩

/-- At zero precision the raw cutoff would reject every nonnegative input.
Retain just the minimizers there. Every positive precision uses the same
unreduced pair directly in the series computation. -/
def numerator (b : ℕ) (u m Q : ℚ) : ℕ :=
  let x := exponentNum u m Q
  if b = 0 then (if x = 0 then 1 else 0) else Series.coin b x (exponentDen u m Q)

theorem numerator_coin (hb : 0 < b) (u m Q : ℚ) :
    numerator b u m Q = Series.coin b (exponentNum u m Q) (exponentDen u m Q) :=
  ite_eq_right hb.ne'

/-- At zero precision a raw series call loses even a zero exponent. -/
theorem raw_zero (h : m ≤ u) (Q : ℚ) :
    Series.coin 0 (exponentNum u m Q) (exponentDen u m Q) = 0 := by
  rw [Series.coin, show Int.ofNat 0 = 0 from rfl, zero_mul,
    ite_eq_left (exponentNum_nonneg h Q)]

/-- The explicit zero-precision convention assigns one ticket to every tie. -/
theorem numerator_zero (u m Q : ℚ) : numerator 0 u m Q = if u = m then 1 else 0 := by
  have he : exponentNum u m Q = 0 ↔ u = m := by
    rw [exponentNum, mul_eq_zero, or_iff_left (by exact_mod_cast Q.den_ne_zero : (Q.den : ℤ) ≠ 0),
      gap, sub_eq_zero]
    constructor
    · intro h
      apply le_antisymm
      · rw [Rat.le_iff]
        exact h.le
      · rw [Rat.le_iff]
        exact h.ge
    · rintro rfl
      rfl
  simp only [numerator, ite_true, he]

theorem numerator_min (b : ℕ) (m : ℚ) (hQ : 0 < Q) : numerator b m m Q = 2 ^ b := by
  have h : exponentNum m m Q = 0 := by rw [exponentNum, gap, sub_self, zero_mul]
  by_cases hb : b = 0
  · simp [numerator, hb, h]
  · rw [numerator_coin (Nat.pos_of_ne_zero hb), h]
    exact IntegerReverse.coin_zero (Nat.pos_of_ne_zero hb) (exponentDen_pos _ _ hQ)

theorem numerator_spec (b : ℕ) (h : m ≤ u) (hQ : 0 < Q) :
    numerator b u m Q ≤ 2 ^ b ∧
    |(numerator b u m Q : ℝ) / 2 ^ b - Real.exp (-π * (((u - m) / Q : ℚ) : ℝ))| ≤
      1 / 2 ^ b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have hx : (0 : ℝ) ≤ (((u - m) / Q : ℚ) : ℝ) :=
      Rat.cast_nonneg.mpr (div_nonneg (sub_nonneg.mpr h) hQ.le)
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr Real.pi_pos.le) hx)
    have hp := Real.exp_pos (-π * (((u - m) / Q : ℚ) : ℝ))
    have hn : numerator 0 u m Q ≤ 1 := by
      simp only [numerator, ite_true]
      split <;> decide
    have hn' : (numerator 0 u m Q : ℝ) ≤ 1 := by exact_mod_cast hn
    rw [pow_zero, pow_zero, div_one, div_one, abs_le]
    have hz := Nat.cast_nonneg (α := ℝ) (numerator 0 u m Q)
    exact ⟨hn, by constructor <;> linarith only [he, hp, hn', hz]⟩
  · rw [numerator_coin hb, exponent_eq, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast,
      ← one_div_pow]
    exact Series.coin_spec b (exponentNum_nonneg h _) (exponentDen_pos _ _ hQ)

#print axioms gap
#print axioms exponentNum
#print axioms exponentDen
#print axioms numerator
#print axioms Suffix.minimum
#print axioms Suffix.store
#print axioms Suffix.total
#print axioms Suffix.tapeBits
#print axioms Suffix.attempt
#print axioms Suffix.drawIndex
#print axioms Suffix.lookup
#print axioms Suffix.draw
#print axioms Suffix.drawMany
#print axioms gap_nonneg
#print axioms exponentNum_nonneg
#print axioms exponentDen_pos
#print axioms exponent_eq
#print axioms gap_width
#print axioms exponent_spec
#print axioms signed_width
#print axioms numerator_coin
#print axioms raw_zero
#print axioms numerator_zero
#print axioms numerator_min
#print axioms numerator_spec

end CVPRelease.IntegerTable
