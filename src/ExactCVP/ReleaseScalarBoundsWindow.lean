import ExactCVP.ReleaseScalarBoundsBudget

/-!
# Direct indexing and signed coordinate bounds

All window calculations use two integer endpoints. No range or set of
candidates is materialized. The bound for a coordinate retains the actual
numerator of the center until the last bit-length estimate.
-/

namespace CVPRelease.ScalarBounds

open GDD.Sampling

def radius (q : ℚ) (p : ℕ) : ℕ := 4 * width q * (p + 3)

def count (q c : ℚ) (p : ℕ) : ℕ :=
  let r := radius q p
  (upper c r + 1 - lower c r).toNat

def indexBits (q c : ℚ) (p : ℕ) : ℕ := bits (count q c p - 1)

def tapeBits (q c : ℚ) (p : ℕ) : ℕ := attempts p * (indexBits q c p + coinBits p)

/-- An out-of-range index consumes a trial with no candidate. -/
def decode (q c : ℚ) (p i : ℕ) : Option ℤ :=
  if i < count q c p then some (lower c (radius q p) + i) else none

theorem radius_eq {q : ℚ} (hq : 0 < q) (p : ℕ) :
    radius q p = scalarRadius (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)) := by
  rw [scalarBudgetT_eq, scalarRadius_eq, radius, width_eq hq]

theorem count_eq {q : ℚ} (hq : 0 < q) (c : ℚ) (p : ℕ) :
    count q c p = scalarWindowCount (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)) := by
  simp only [count, radius_eq hq, upper_eq, lower_eq, scalarWindowCount]

theorem indexBits_eq {q : ℚ} (hq : 0 < q) (c : ℚ) (p : ℕ) :
    indexBits q c p = scalarIndexBits (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)) := by
  rw [indexBits, bits_eq_size, count_eq hq, scalarIndexBits, clog_two_eq_size]

theorem tapeBits_eq {q : ℚ} (hq : 0 < q) (c : ℚ) (p : ℕ) :
    tapeBits q c p = scalarBudgetJ (scalarBudgetT (1 / 2 ^ p)) *
      (scalarIndexBits (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)) +
        scalarBudgetCoinBits (1 / 2 ^ p)) := by
  rw [tapeBits, scalarBudgetJ_dyadic, indexBits_eq hq, scalarBudgetCoinBits_eq]

theorem tapeBits_le {q : ℚ} {w p : ℕ} (c : ℚ) (hq : 0 < q) (hw : ratBits q ≤ w) (hp : 1 ≤ p) :
    tapeBits q c p ≤ tapeBound w p := by
  rw [tapeBits_eq hq]
  exact tape_le _ hq hw hp

theorem decode_eq {q : ℚ} (hq : 0 < q) (c : ℚ) (p i : ℕ) :
    let b := scalarCeilWidth q
    let T := scalarBudgetT (1 / 2 ^ p)
    decode q c p i = if i < scalarWindowCount (.shifted c) b T then
      some (scalarWindowValue (.shifted c) b T i) else none := by
  simp only [decode, count_eq hq, radius_eq hq, lower_eq, scalarWindowValue]

theorem decode_mem {q c : ℚ} {p i : ℕ} {k : ℤ} (hq : 0 < q) (hk : decode q c p i = some k) :
    k ∈ scalarWindow (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)) := by
  rw [decode_eq hq] at hk
  split at hk
  · rename_i hi
    cases hk
    exact scalarWindowValue_mem hi
  · contradiction

theorem decode_index {q c : ℚ} {p : ℕ} {k : ℤ} (hq : 0 < q)
    (hk : k ∈ scalarWindow (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p))) :
    decode q c p (scalarWindowIndex (.shifted c) (scalarCeilWidth q)
      (scalarBudgetT (1 / 2 ^ p)) k) = some k := by
  rw [decode_eq hq, ite_eq_left (scalarWindowIndex_lt hk), scalarWindowValue_index hk]

/-- The two endpoint bounds hold even for a degenerate radius. -/
theorem endpoint_magnitudes (c : ℚ) (b T : ℕ) :
    (scalarWindowLo (.shifted c) b T).natAbs ≤ c.num.natAbs + scalarRadius b T ∧
    (scalarWindowHi (.shifted c) b T).natAbs ≤ c.num.natAbs + scalarRadius b T := by
  rw [← lower_eq, ← upper_eq, lower, upper]
  constructor
  · refine (Int.natAbs_sub_le _ _).trans ?_
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    exact Nat.add_le_add_right ((Int.natAbs_ediv_le_natAbs _ _).trans_eq (Int.natAbs_neg _)) _
  · refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_natCast]
    exact Nat.add_le_add_right (Int.natAbs_ediv_le_natAbs _ _) _

theorem window_magnitude {c : ℚ} {b T : ℕ} {k : ℤ}
    (hk : k ∈ scalarWindow (.shifted c) b T) : k.natAbs ≤ c.num.natAbs + scalarRadius b T := by
  obtain ⟨hl, hu⟩ := endpoint_magnitudes c b T
  have hk₁ := hk.2.1
  have hk₂ := hk.2.2
  omega

theorem window_abs {c : ℚ} {b T : ℕ} {k : ℤ}
    (hk : k ∈ scalarWindow (.shifted c) b T) :
    |k| ≤ (c.num.natAbs : ℤ) + (scalarRadius b T : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast window_magnitude hk

/-- A direct bound on the value, independent of the particular numerator. -/
theorem coordinate_magnitude {q c : ℚ} {w p : ℕ} {k : ℤ} (hq : 0 < q)
    (hw : ratBits q ≤ w) (hc : ratBits c ≤ w)
    (hk : k ∈ scalarWindow (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p))) :
    k.natAbs < 2 ^ w + 4 * 2 ^ ((w + 1) / 2) * (p + 3) := by
  refine (window_magnitude hk).trans_lt ?_
  rw [scalarRadius_eq, scalarBudgetT_eq]
  exact Nat.add_lt_add_of_lt_of_le (ratBits_le_iff_lt.mp hc).1
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (scalarCeilWidth_le hq hw)))

theorem coordinate_limit_size {q c : ℚ} {w p : ℕ} (hq : 0 < q) (hw : ratBits q ≤ w)
    (hc : ratBits c ≤ w) (hp : 1 ≤ p) :
    (c.num.natAbs + scalarRadius (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p))).size ≤
      w + p + 4 := by
  have ha := (ratBits_le_iff_lt.mp hc).1.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ w + p + 3 by omega))
  have hb := (radius_le_pow hq hw hp).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show (w + 1) / 2 + p + 3 ≤ w + p + 3 by omega))
  rw [Nat.size_le, pow_succ]
  omega

theorem endpoint_signedBits {q c : ℚ} {w p : ℕ} (hq : 0 < q) (hw : ratBits q ≤ w)
    (hc : ratBits c ≤ w) (hp : 1 ≤ p) :
    let d := ScalarDomain.shifted c
    let b := scalarCeilWidth q
    let T := scalarBudgetT (1 / 2 ^ p)
    signedBits (scalarWindowLo d b T) ≤ w + p + 5 ∧
    signedBits (scalarWindowHi d b T) ≤ w + p + 5 := by
  dsimp only
  obtain ⟨hl, hu⟩ := endpoint_magnitudes c (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p))
  have hs := coordinate_limit_size hq hw hc hp
  rw [signedBits_eq, signedBits_eq]
  exact ⟨Nat.succ_le_succ ((Nat.size_le_size hl).trans hs),
    Nat.succ_le_succ ((Nat.size_le_size hu).trans hs)⟩

theorem coordinate_size {q c : ℚ} {w p : ℕ} {k : ℤ} (hq : 0 < q) (hw : ratBits q ≤ w)
    (hc : ratBits c ≤ w) (hp : 1 ≤ p)
    (hk : k ∈ scalarWindow (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p))) :
    k.natAbs.size ≤ w + p + 4 :=
  (Nat.size_le_size (window_magnitude hk)).trans (coordinate_limit_size hq hw hc hp)

theorem coordinate_signedBits {q c : ℚ} {w p : ℕ} {k : ℤ} (hq : 0 < q) (hw : ratBits q ≤ w)
    (hc : ratBits c ≤ w) (hp : 1 ≤ p)
    (hk : k ∈ scalarWindow (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p))) :
    signedBits k ≤ w + p + 5 := by
  rw [signedBits_eq]
  exact Nat.succ_le_succ (coordinate_size hq hw hc hp hk)

/-- The mode actually fits the center's own numerator magnitude. -/
theorem mode_magnitude (c : ℚ) : (ScalarDomain.shifted c).mode.natAbs ≤ c.num.natAbs := by
  have hl : ⌊c⌋ ≤ (ScalarDomain.shifted c).mode := by
    have h₁ := Int.floor_le c
    have h₂ := round_le_add_half (-c)
    rw [ScalarDomain.mode]
    by_contra! h
    have h' : ((-round (-c) + 1 : ℤ) : ℚ) ≤ ⌊c⌋ := by exact_mod_cast h
    push_cast at h'
    linarith
  have hu : (ScalarDomain.shifted c).mode ≤ ⌈c⌉ := by
    have h₁ := Int.le_ceil c
    have h₂ := sub_half_lt_round (-c)
    rw [ScalarDomain.mode]
    by_contra! h
    have h' : ((⌈c⌉ + 1 : ℤ) : ℚ) ≤ ↑(-round (-c)) := by exact_mod_cast h
    push_cast at h'
    linarith
  rw [Rat.floor_def'] at hl
  rw [Rat.ceil_def'] at hu
  have h₁ := Int.natAbs_ediv_le_natAbs c.num (c.den : ℤ)
  have h₂ := Int.natAbs_ediv_le_natAbs (-c.num) (c.den : ℤ)
  rw [Int.natAbs_neg] at h₂
  omega

theorem mode_signedBits {c : ℚ} {w : ℕ} (hc : ratBits c ≤ w) :
    signedBits (ScalarDomain.shifted c).mode ≤ w + 1 := by
  rw [signedBits_eq]
  exact Nat.succ_le_succ ((Nat.size_le_size (mode_magnitude c)).trans (ratBits_le.mp hc).1)

end CVPRelease.ScalarBounds
