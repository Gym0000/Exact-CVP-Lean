import ExactCVP.ReleaseExpLoopText

/-!
# Widths of the physical intermediate results

The new denominator dominates the common multiplier. The new numerator
dominates its first summand. Thus the loop needs no extra field bits.
Only the final scale product and rounding addition need a larger bound.
-/

namespace CVPRelease.ExpLoop

open LinftySVP.Algorithm
open Series

theorem scale_eq (h : ℕ) : scale h = (2 : ℤ) ^ (h + 1) := by
  change ((2 ^ (h+1) : ℕ) : ℤ) = _
  simp

theorem scale_bits (h : ℕ) : bits (scale h) = h + 2 := by
  change Nat.size (2 ^ (h+1)) = _
  exact Nat.size_pow

theorem input_width {w k h : ℕ} {u v : ℤ} (x : InputBits w u v k h) : h + 2 ≤ w :=
  (scale_bits h).symm.trans_le x.dyadic

theorem bits_of_le {x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y) : bits x ≤ bits y :=
  Nat.size_le_size (show x.natAbs ≤ y.natAbs by omega)

/-- The sign and index facts needed for both the update and the final division. -/
structure Valid (i : ℕ) (a : ExpSum) : Prop where
  positive : 0 < a.den
  dominates : a.den ≤ a.num
  nonneg : 0 ≤ a.power
  index : a.index = (i : ℤ)

theorem Valid.factor_pos {i : ℕ} {a : ExpSum} {v : ℤ} (s : Valid i a)
    (hv : 0 < v) : 0 < v * (a.index + 1) := by
  rw [s.index]
  exact mul_pos hv (by omega)

theorem partialSum_valid {u v : ℤ} (hu : 0 ≤ u) (hv : 0 < v) (i : ℕ) :
    Valid i (partialSum u v i) := by
  induction i with
  | zero => exact ⟨Int.zero_lt_one, le_rfl, Int.zero_lt_one.le, rfl⟩
  | succ i ih =>
    have ht := ih.factor_pos hv
    have hf := mul_nonneg ih.nonneg hu
    have hle := mul_le_mul_of_nonneg_right ih.dominates ht.le
    rw [partialSum]
    exact ⟨mul_pos ih.positive ht, hle.trans (le_add_of_nonneg_right hf),
      hf, by simp [ExpSum.step, ih.index]⟩

/-- The two transient products that are not themselves fields. -/
theorem step_products {a : ExpSum} {b i : ℕ} {u v : ℤ}
    (hu : 0 ≤ u) (hv : 0 < v) (s : Valid i a) (next : FieldBits b (a.step u v)) :
    bits (v * (a.index + 1)) ≤ b ∧
    bits (a.num * (v * (a.index + 1))) ≤ b := by
  have ht := (s.factor_pos hv).le
  have hn := s.positive.le.trans s.dominates
  have h1 : 1 ≤ a.den := s.positive
  exact ⟨(bits_of_le ht (le_mul_of_one_le_left ht h1)).trans next.den,
    (bits_of_le (mul_nonneg hn ht) (le_add_of_nonneg_right (mul_nonneg s.nonneg hu))).trans
      next.num⟩

/-- The guard is data, so even an iteration count exceeding the address
limit is charged according to its input length. -/
theorem counter_bits {j k w : ℕ} (hj : j ≤ k) (hk : bits (k : ℤ) ≤ w) :
    bits (j : ℤ) ≤ w :=
  (Nat.size_le_size hj).trans hk

/-- Every intermediate word in the last block is bounded, including the
dividend after adding the numerator and the doubled divisor. -/
theorem round_products {a : ExpSum} {b w h : ℕ}
    (hs : bits (scale h) ≤ w) (f : FieldBits b a) :
    bits (scale h * a.den) ≤ w + b ∧
    bits (scale h * a.den + a.num) ≤ w + b + 1 ∧
    bits (a.num + a.num) ≤ b + 1 := by
  have p := (LinftySVP.Random.bits_mul_le _ _).trans (Nat.add_le_add hs f.den)
  exact ⟨p, LinftySVP.Random.bits_add_le _ _ p (f.num.trans (Nat.le_add_left ..)),
    LinftySVP.Random.bits_add_le _ _ f.num f.num⟩

/-- The signed result of ediv already is the integer specified by round. -/
theorem round_eq (h : ℕ) {a : ExpSum} (hd : 0 < a.den) (hn : a.den ≤ a.num) :
    (scale h * a.den + a.num) / (a.num + a.num) = (Series.round h a : ℤ) := by
  rw [← two_mul]
  have hp := hd.trans_le hn
  have hs : 0 ≤ scale h := Int.natCast_nonneg _
  have hq := Int.ediv_nonneg (add_nonneg (mul_nonneg hs hd.le) hp.le)
    (show 0 ≤ 2 * a.num by omega)
  exact (Int.toNat_of_nonneg hq).symm

/-- Rounding the scaled reciprocal of a value at least one returns at most
the full scale, including equality when the original sum equals one. -/
theorem round_le (h : ℕ) {a : ExpSum} (hd : 0 < a.den) (hn : a.den ≤ a.num) :
    Series.round h a ≤ 2 ^ h := by
  have hp := hd.trans_le hn
  have hs : 0 ≤ scale h := Int.natCast_nonneg _
  have mul := mul_le_mul_of_nonneg_left hn hs
  have e : scale h = ((2 ^ h : ℕ) : ℤ) * 2 := by
    rw [scale_eq, pow_succ]
    simp
  have lt : (Series.round h a : ℤ) < ((2 ^ h : ℕ) : ℤ) + 1 := by
    rw [← round_eq h hd hn, Int.ediv_lt_iff_lt_mul (by omega : 0 < a.num + a.num)]
    refine lt_of_le_of_lt (add_le_add_left mul a.num) ?_
    rw [e]
    nlinarith
  omega

theorem round_bits (h : ℕ) {a : ExpSum} (hd : 0 < a.den) (hn : a.den ≤ a.num) :
    bits (Series.round h a : ℤ) ≤ h + 1 :=
  (Nat.size_le_size (round_le h hd hn)).trans_eq Nat.size_pow

end CVPRelease.ExpLoop
