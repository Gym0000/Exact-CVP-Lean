import ExactCVP.ReleaseScalarBoundsSampler

/-!
# Sizes of the remaining operands

These estimates include the arguments of endpoint rounding, intermediate
integer quotients in the mode computation, and all rational leaves of
the relative-exponent expression.
-/

namespace CVPRelease.ScalarBounds

open GDD.Sampling

theorem ratBits_neg (x : ℚ) : ratBits (-x) = ratBits x := by
  rw [ratBits, ratBits, Rat.neg_num, Rat.neg_den, Int.natAbs_neg]

theorem ratBits_inv {x : ℚ} (hx : 0 < x) : ratBits x⁻¹ = ratBits x := by
  have hn := Rat.num_pos.mpr hx
  rw [ratBits, ratBits, Rat.num_inv, Rat.den_inv, Int.sign_eq_one_of_pos hn, one_mul,
    Int.natAbs_natCast, ite_eq_right hn.ne', max_comm]

theorem ratBits_intCast {z : ℤ} {a : ℕ} (ha : 0 < a) (hz : z.natAbs.size ≤ a) :
    ratBits (z : ℚ) ≤ a := by
  rw [ratBits_le, Rat.num_intCast, Rat.den_intCast, Nat.size_one]
  exact ⟨hz, ha⟩

/-- Rational arguments to the two endpoint roundings, including the
potentially large denominator of the center. -/
theorem endpoint_argument_bits {q c : ℚ} {w p : ℕ} (hq : 0 < q) (hw : ratBits q ≤ w)
    (hc : ratBits c ≤ w) (hp : 1 ≤ p) :
    let r := scalarRadius (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p))
    ratBits (c - (r : ℚ)) ≤ 2 * w + p + 5 ∧
      ratBits (c + (r : ℚ)) ≤ 2 * w + p + 5 := by
  let r := scalarRadius (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p))
  have hr : (r : ℤ).natAbs.size ≤ w + p + 4 := by
    rw [Int.natAbs_natCast]
    exact (radius_size hq hw hp).trans (by omega)
  have hl := (offset_spec hc hr).width (by omega)
  have hu := (offset_spec (c := -c) (by rwa [ratBits_neg] : ratBits (-c) ≤ w) hr).width (by omega)
  rw [Int.cast_natCast] at hl hu
  rw [sub_neg_eq_add, add_comm] at hu
  rw [← ratBits_neg, neg_sub] at hl
  exact ⟨hl.trans (by omega), hu.trans (by omega)⟩

/-- In the mode formula the quotient has no more magnitude bits than the
doubled center numerator, even when the dividend is negative. -/
theorem nearest_intermediates {c : ℚ} {w : ℕ} (hc : ratBits c ≤ w) :
    let t := -2 * c.num
    let u := t / (c.den : ℤ)
    t.natAbs.size ≤ w + 1 ∧ u.natAbs.size ≤ w + 1 ∧ (u + 1).natAbs.size ≤ w + 2 ∧
      signedBits (nearest c) ≤ w + 1 := by
  have ht : (-2 * c.num).natAbs.size ≤ w + 1 := by
    rw [Int.natAbs_mul, Nat.size_le, pow_succ, Int.natAbs_neg]
    change 2 * c.num.natAbs < _
    have := (ratBits_le_iff_lt.mp hc).1
    omega
  have hu := (Nat.size_le_size (Int.natAbs_ediv_le_natAbs (-2 * c.num) (c.den : ℤ))).trans ht
  refine ⟨ht, hu, (Nat.size_le_size (Int.natAbs_add_le _ _)).trans (size_add hu ?_), ?_⟩
  · rw [Int.natAbs_one, Nat.size_one]
    omega
  · rw [nearest_eq]
    exact mode_signedBits hc

theorem count_positive (q c : ℚ) (p : ℕ) :
    0 < scalarWindowCount (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)) :=
  Nat.zero_le _ |>.trans_lt (scalarWindowIndex_lt
    (scalarMode_mem_window _ (scalarCeilWidth_pos _) (scalarBudgetT_pos _)))

theorem count_intermediates {q c : ℚ} {w p : ℕ} (hq : 0 < q) (hw : ratBits q ≤ w)
    (hc : ratBits c ≤ w) (hp : 1 ≤ p) :
    let b := scalarCeilWidth q
    let T := scalarBudgetT (1 / 2 ^ p)
    let lo := scalarWindowLo (.shifted c) b T
    let hi := scalarWindowHi (.shifted c) b T
    signedBits (hi + 1) ≤ w + p + 6 ∧
    0 < hi + 1 - lo ∧ signedBits (hi + 1 - lo) ≤ (w + 1) / 2 + p + 6 := by
  have hu := (endpoint_signedBits hq hw hc hp).2
  rw [signedBits_eq] at hu
  have hn := count_positive q c p
  have hs := count_size (.shifted c) hq hw hp
  rw [scalarWindowCount] at hn hs
  dsimp only
  rw [signedBits_eq, signedBits_eq]
  refine ⟨Nat.succ_le_succ ((Nat.size_le_size (Int.natAbs_add_le _ _)).trans
    (size_add (a := w + p + 4) (by omega) ?_)), by omega, ?_⟩
  · rw [Int.natAbs_one, Nat.size_one]
    omega
  · exact Nat.succ_le_succ ((Nat.size_le_size (by omega)).trans hs)

/-- A convenient projection of the individual certificates onto canonical
rational magnitudes, in the order used to form the exponent. -/
theorem constituent_bits {q c : ℚ} {w p : ℕ} {k : ℤ} (hq : 0 < q) (hw : ratBits q ≤ w)
    (hc : ratBits c ≤ w) (hp : 1 ≤ p)
    (hk : k ∈ scalarWindow (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p))) :
    let m := (ScalarDomain.shifted c).mode
    let u := (k : ℚ) - c
    let v := (m : ℚ) - c
    ratBits (k : ℚ) ≤ w + p + 4 ∧
    ratBits (m : ℚ) ≤ w ∧
    ratBits u ≤ 2 * w + p + 3 ∧
    ratBits v ≤ w ∧
    ratBits (u ^ 2) ≤ 4 * w + 2 * p + 6 ∧
    ratBits (v ^ 2) ≤ 2 * w ∧
    ratBits (u ^ 2 - v ^ 2) ≤ 4 * w + 2 * p + 6 ∧
    ratBits q⁻¹ ≤ w ∧
    ratBits (scalarRelativeExponent (.shifted c) q k) ≤ 5 * w + 2 * p + 6 := by
  have h := candidate_bounds hq hw hc hp hk
  have hm := (Nat.size_le_size (mode_magnitude c)).trans (ratBits_le.mp hc).1
  exact ⟨ratBits_intCast (by omega) (coordinate_size hq hw hc hp hk),
    ratBits_intCast ((ratBits_pos c).trans_le hc) hm,
    h.offset.width (by omega), h.modeOffset.width le_rfl,
    h.square.width (by omega), h.modeSquare.width le_rfl, h.gap.width (by omega),
    (ratBits_inv hq).le.trans hw, h.exponent.width (by omega)⟩

end CVPRelease.ScalarBounds
