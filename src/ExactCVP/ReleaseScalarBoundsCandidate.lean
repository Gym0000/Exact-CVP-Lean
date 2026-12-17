import ExactCVP.ReleaseScalarBoundsExponent

/-!
# Per-candidate certificates

The center cancels before the offset is squared. The window radius bounds
the scaled offset and nearest-integer rounding gives an even smaller modal
offset. These bounds apply to the exact integers used in the cutoff test.
-/

namespace CVPRelease.ScalarBounds

open GDD.Sampling

/-- The signed half-tie rule also gives a bound on the scaled modal offset. -/
theorem mode_offset_le (c : ℚ) :
    2 * (offsetNum c (ScalarDomain.shifted c).mode).natAbs ≤ c.den := by
  have h : |(((ScalarDomain.shifted c).mode : ℚ) - c)| ≤ 1 / 2 := by
    rw [ScalarDomain.mode, Int.cast_neg, show -(round (-c) : ℚ) - c = -c - round (-c) by ring]
    exact abs_sub_round (-c)
  have hd : (0 : ℚ) < c.den := by exact_mod_cast c.den_pos
  rw [offset_eq, abs_div, abs_of_pos hd, div_le_iff₀ hd, ← Int.cast_abs, Int.abs_eq_natAbs] at h
  have h' : (2 : ℚ) * (offsetNum c (ScalarDomain.shifted c).mode).natAbs ≤ c.den := by
    rw [Int.cast_natCast] at h
    linarith
  exact_mod_cast h'

theorem mode_offset_spec {c : ℚ} {w : ℕ} (hc : ratBits c ≤ w) :
    FractionSpec (((ScalarDomain.shifted c).mode : ℚ) - c)
      (offsetNum c (ScalarDomain.shifted c).mode) c.den w w := by
  refine ⟨by exact_mod_cast c.den_pos, ?_, ?_, ?_⟩
  · rw [Int.cast_natCast, offset_eq]
  · have := mode_offset_le c
    exact (Nat.size_le_size (by omega)).trans (ratBits_le.mp hc).2
  · rw [Int.natAbs_natCast]
    exact (ratBits_le.mp hc).2

theorem window_offset_spec {q c : ℚ} {w p : ℕ} {k : ℤ} (hq : 0 < q) (hw : ratBits q ≤ w)
    (hc : ratBits c ≤ w) (hp : 1 ≤ p)
    (hk : k ∈ scalarWindow (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p))) :
    FractionSpec ((k : ℚ) - c) (offsetNum c k) c.den (2 * w + p + 3) w := by
  refine ⟨by exact_mod_cast c.den_pos, ?_, ?_, ?_⟩
  · rw [Int.cast_natCast, offset_eq]
  · rw [Nat.size_le]
    have hr := (radius_le_pow hq hw hp).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (w + 1) / 2 + p + 3 ≤ w + p + 3 by omega))
    calc
      _ ≤ _ := offsetNum_abs hk
      _ ≤ 2 ^ (w + p + 3) * c.den := Nat.mul_le_mul_right c.den hr
      _ < 2 ^ (w + p + 3) * 2 ^ w :=
        Nat.mul_lt_mul_of_pos_left (ratBits_le_iff_lt.mp hc).2 (by positivity)
      _ = _ := by rw [← pow_add, show w + p + 3 + w = 2 * w + p + 3 by omega]
  · rw [Int.natAbs_natCast]
    exact (ratBits_le.mp hc).2

/-- All nontrivial rational subexpressions are certified with separate
numerator and denominator lengths. Each field also gives the integer formula. -/
structure CandidateBounds (q c : ℚ) (w p : ℕ) (k : ℤ) : Prop where
  mem : k ∈ scalarWindow (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p))
  magnitude : k.natAbs < 2 ^ w + 4 * 2 ^ ((w + 1) / 2) * (p + 3)
  signed : signedBits k ≤ w + p + 5
  modeSigned : signedBits (ScalarDomain.shifted c).mode ≤ w + 1
  product : (k * (c.den : ℤ)).natAbs.size ≤ 2 * w + p + 4
  modeProduct : ((ScalarDomain.shifted c).mode * (c.den : ℤ)).natAbs.size ≤ 2 * w
  offset : FractionSpec ((k : ℚ) - c) (offsetNum c k) c.den (2 * w + p + 3) w
  modeOffset : FractionSpec (((ScalarDomain.shifted c).mode : ℚ) - c)
    (offsetNum c (ScalarDomain.shifted c).mode) c.den w w
  square : FractionSpec (((k : ℚ) - c) ^ 2) (squareNum c k) (squareDen c)
    (4 * w + 2 * p + 6) (2 * w)
  modeSquare : FractionSpec ((((ScalarDomain.shifted c).mode : ℚ) - c) ^ 2)
    (squareNum c (ScalarDomain.shifted c).mode) (squareDen c) (2 * w) (2 * w)
  gap : FractionSpec (((k : ℚ) - c) ^ 2 - (((ScalarDomain.shifted c).mode : ℚ) - c) ^ 2)
    (gapNum c k) (squareDen c) (4 * w + 2 * p + 6) (2 * w)
  exponent : FractionSpec (scalarRelativeExponent (.shifted c) q k)
    (exponentNum q c k) (exponentDen q c) (5 * w + 2 * p + 6) (3 * w)
  range : 0 ≤ scalarRelativeExponent (.shifted c) q k ∧
    scalarRelativeExponent (.shifted c) q k ≤
      (scalarRadius (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)) : ℚ) ^ 2 * q.den

theorem candidate_bounds {q c : ℚ} {w p : ℕ} {k : ℤ} (hq : 0 < q) (hw : ratBits q ≤ w)
    (hc : ratBits c ≤ w) (hp : 1 ≤ p)
    (hk : k ∈ scalarWindow (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p))) :
    CandidateBounds q c w p k := by
  have h₁ := window_offset_spec hq hw hc hp hk
  have h₂ := mode_offset_spec hc
  have hs := square_spec h₁
  rw [show 2 * (2 * w + p + 3) = 4 * w + 2 * p + 6 by omega] at hs
  have hg := gap_spec hs
  have he := exponent_spec hq hw hg
  rw [show 4 * w + 2 * p + 6 + w = 5 * w + 2 * p + 6 by omega,
    show 2 * w + w = 3 * w by omega] at he
  refine ⟨hk, coordinate_magnitude hq hw hc hk, coordinate_signedBits hq hw hc hp hk,
    mode_signedBits hc, ?_, ?_, h₁, h₂, hs, square_spec h₂, hg, he, exponent_range hq hk⟩
  · exact (offset_product_size hc (coordinate_size hq hw hc hp hk)).trans (by omega)
  · have hm := (Nat.size_le_size (mode_magnitude c)).trans (ratBits_le.mp hc).1
    exact (offset_product_size hc hm).trans (by omega)

theorem mode_bounds {q c : ℚ} {w p : ℕ} (hq : 0 < q) (hw : ratBits q ≤ w)
    (hc : ratBits c ≤ w) (hp : 1 ≤ p) :
    CandidateBounds q c w p (ScalarDomain.shifted c).mode :=
  candidate_bounds hq hw hc hp (scalarMode_mem_window _ (scalarCeilWidth_pos _) (scalarBudgetT_pos _))

theorem scalarRelativeExponent_bits {q c : ℚ} {w p : ℕ} {k : ℤ} (hq : 0 < q)
    (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) (hp : 1 ≤ p)
    (hk : k ∈ scalarWindow (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p))) :
    let x := scalarRelativeExponent (.shifted c) q k
    ratBits x ≤ 5 * w + 2 * p + 6 ∧ signedBits x.num ≤ 5 * w + 2 * p + 7 ∧ x.den.size ≤ 3 * w := by
  have h := (candidate_bounds hq hw hc hp hk).exponent
  exact ⟨h.width (by omega), h.signed.2⟩

/-- Integer-only cutoff. The rounding callback sees the exact unreduced
fraction and is called only below the threshold. -/
def cutoffNumerator (q c : ℚ) (h : ℕ) (roundFrac : ℤ → ℤ → ℕ) (k : ℤ) : ℕ :=
  let n := exponentNum q c k
  let d := exponentDen q c
  if (h : ℤ) * d ≤ n then 0 else roundFrac n d

theorem cutoff_iff {q : ℚ} (hq : 0 < q) (c : ℚ) (h : ℕ) (k : ℤ) :
    (h : ℤ) * exponentDen q c ≤ exponentNum q c k ↔
      (h : ℚ) ≤ scalarRelativeExponent (.shifted c) q k := by
  have hd : (0 : ℚ) < exponentDen q c := by exact_mod_cast exponentDen_pos hq c
  rw [scalarRelativeExponent_eq, le_div_iff₀ hd]
  exact_mod_cast Iff.rfl

theorem cutoffNumerator_eq {q : ℚ} (hq : 0 < q) (c : ℚ) (h : ℕ) (roundExp : ℚ → ℕ) (k : ℤ) :
    cutoffNumerator q c h (fun n d => roundExp ((n : ℚ) / d)) k =
      scalarCutoffNumerator (.shifted c) q h roundExp k := by
  simp only [cutoffNumerator, scalarCutoffNumerator, cutoff_iff hq, scalarRelativeExponent_eq]

theorem coinBits_size {p : ℕ} (hp : 1 ≤ p) : (coinBits p).size ≤ p + 6 := by
  have hh := scalarBudgetCoinBits_le hp
  rw [scalarBudgetCoinBits_eq] at hh
  have ht : p < 2 ^ p := Nat.lt_two_pow_self
  rw [Nat.size_le, pow_add]
  norm_num
  omega

theorem cutoff_product_size {q c : ℚ} {w p : ℕ} (hq : 0 < q) (hw : ratBits q ≤ w)
    (hc : ratBits c ≤ w) (hp : 1 ≤ p) :
    ((coinBits p : ℤ) * exponentDen q c).natAbs.size ≤ 3 * w + p + 6 := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact (size_mul (coinBits_size hp) (mode_bounds hq hw hc hp).exponent.den).trans (by omega)

end CVPRelease.ScalarBounds
