import GDD.Sampling.ScalarSampler
import Mathlib

/-!
# Exact binary arithmetic for the shifted scalar sampler

The executable functions below read the reduced integer fields of a rational.
All divisions in these functions are natural or Euclidean integer divisions.
The specifications use Mathlib's binary size and the local GDD definitions.
-/

namespace CVPRelease.ScalarBounds

open GDD.Sampling

/-- Binary magnitude length, with zero encoded by the empty magnitude. -/
def bits (n : ℕ) : ℕ := if n = 0 then 0 else n.log2 + 1

/-- One sign bit, including for zero, followed by the magnitude. -/
def signedBits (z : ℤ) : ℕ := bits z.natAbs + 1

/-- Maximum of the two magnitude lengths, omitting the numerator sign. -/
def ratBits (x : ℚ) : ℕ := max (bits x.num.natAbs) (bits x.den)

theorem bits_eq_size (n : ℕ) : bits n = n.size := by
  by_cases hn : n = 0
  · simp [bits, hn]
  rw [bits, ite_eq_right hn]
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.size_le, Nat.succ_le_iff, Nat.log2_lt hn]

theorem signedBits_eq (z : ℤ) : signedBits z = z.natAbs.size + 1 := by
  rw [signedBits, bits_eq_size]

theorem ratBits_le {x : ℚ} {w : ℕ} :
    ratBits x ≤ w ↔ x.num.natAbs.size ≤ w ∧ x.den.size ≤ w := by
  rw [ratBits, bits_eq_size, bits_eq_size, max_le_iff]

theorem ratBits_le_iff_lt {x : ℚ} {w : ℕ} :
    ratBits x ≤ w ↔ x.num.natAbs < 2 ^ w ∧ x.den < 2 ^ w := by
  rw [ratBits_le, Nat.size_le, Nat.size_le]

theorem ratBits_pos (x : ℚ) : 0 < ratBits x :=
  (Nat.size_pos.mpr x.den_pos).trans_le (ratBits_le.mp le_rfl).2

/-- Reduction of a fraction cannot increase either magnitude. The denominator
may have either sign, and the numerator may vanish. -/
theorem fraction_magnitudes {x : ℚ} {n d : ℤ} (hd : d ≠ 0)
    (he : x = (n : ℚ) / (d : ℚ)) :
    x.num.natAbs ≤ n.natAbs ∧ x.den ≤ d.natAbs := by
  rw [← Rat.divInt_eq_div] at he
  obtain ⟨a, hn, hd'⟩ := Rat.num_den_mk hd he
  have ha : 0 < a.natAbs := Int.natAbs_pos.mpr (fun h => hd (by rw [hd', h, zero_mul]))
  rw [hn, hd', Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
  exact ⟨Nat.le_mul_of_pos_left _ ha, Nat.le_mul_of_pos_left _ ha⟩

theorem ratBits_fraction {x : ℚ} {n d : ℤ} {w : ℕ} (hd : d ≠ 0)
    (he : x = (n : ℚ) / (d : ℚ)) (hn : n.natAbs.size ≤ w) (hdw : d.natAbs.size ≤ w) :
    ratBits x ≤ w := by
  obtain ⟨h₁, h₂⟩ := fraction_magnitudes hd he
  exact ratBits_le.mpr ⟨(Nat.size_le_size h₁).trans hn, (Nat.size_le_size h₂).trans hdw⟩

theorem size_mul {m n a b : ℕ} (hm : m.size ≤ a) (hn : n.size ≤ b) :
    (m * n).size ≤ a + b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp hm) (Nat.size_le.mp hn)

theorem size_add {m n a : ℕ} (hm : m.size ≤ a) (hn : n.size ≤ a) :
    (m + n).size ≤ a + 1 := by
  rw [Nat.size_le, pow_succ]
  have h₁ := Nat.size_le.mp hm
  have h₂ := Nat.size_le.mp hn
  omega

theorem size_sub_int {x y : ℤ} {a : ℕ} (hx : x.natAbs.size ≤ a) (hy : y.natAbs.size ≤ a) :
    (x - y).natAbs.size ≤ a + 1 :=
  (Nat.size_le_size (Int.natAbs_sub_le _ _)).trans (size_add hx hy)

/-- This also handles counts zero and one, each requiring zero index bits. -/
theorem clog_two_eq_size (n : ℕ) : Nat.clog 2 n = (n - 1).size := by
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), Nat.size_le]
  have : 0 < 2 ^ k := by positivity
  omega

theorem clog_four_eq_size (n : ℕ) : Nat.clog 4 n = ((n - 1).size + 1) / 2 := by
  rw [show 4 = 2 ^ 2 by decide, Nat.clog_pow_left, clog_two_eq_size]

/-- Positive rational ceiling via the quotient of the predecessor. -/
def ceilPositive (q : ℚ) : ℕ := (q.num.natAbs - 1) / q.den + 1

theorem num_abs_cast {q : ℚ} (hq : 0 < q) : (q.num.natAbs : ℚ) = q.num := by
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le]

theorem ceilPositive_eq {q : ℚ} (hq : 0 < q) : ceilPositive q = ⌈q⌉₊ := by
  have hn := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne'
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  apply eq_of_forall_ge_iff
  intro k
  rw [ceilPositive, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul q.den_pos, Nat.ceil_le]
  calc
    _ ↔ q.num.natAbs ≤ k * q.den := by omega
    _ ↔ (q.num.natAbs : ℚ) / q.den ≤ k := by
      rw [div_le_iff₀ hd]
      exact_mod_cast Iff.rfl
    _ ↔ _ := by rw [num_abs_cast hq, Rat.num_div_den]

theorem ceil_le_num {q : ℚ} (hq : 0 < q) : ⌈q⌉₊ ≤ q.num.natAbs := by
  rw [← ceilPositive_eq hq, ceilPositive]
  have hn := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne'
  have := Nat.div_le_self (q.num.natAbs - 1) q.den
  omega

/-- Binary shift count for the power-of-two width. -/
def widthShift (q : ℚ) : ℕ := (bits ((q.num.natAbs - 1) / q.den) + 1) / 2

def width (q : ℚ) : ℕ := Nat.pow 2 (widthShift q)

theorem widthShift_eq {q : ℚ} (hq : 0 < q) : widthShift q = Nat.clog 4 ⌈q⌉₊ := by
  rw [clog_four_eq_size, ← ceilPositive_eq hq, ceilPositive, Nat.add_sub_cancel,
    widthShift, bits_eq_size]

theorem width_def (q : ℚ) : width q = 2 ^ widthShift q := rfl

theorem width_eq {q : ℚ} (hq : 0 < q) : width q = scalarCeilWidth q := by
  rw [width_def, widthShift_eq hq, scalarCeilWidth]

theorem widthShift_le {q : ℚ} {w : ℕ} (hw : ratBits q ≤ w) : widthShift q ≤ (w + 1) / 2 := by
  have h := (Nat.size_le_size ((Nat.div_le_self (q.num.natAbs - 1) q.den).trans
    (Nat.sub_le _ _))).trans (ratBits_le.mp hw).1
  rw [widthShift, bits_eq_size]
  omega

theorem scalarCeilWidth_le {q : ℚ} {w : ℕ} (hq : 0 < q) (hw : ratBits q ≤ w) :
    scalarCeilWidth q ≤ 2 ^ ((w + 1) / 2) := by
  rw [← width_eq hq, width_def]
  exact Nat.pow_le_pow_right (by decide) (widthShift_le hw)

theorem scalarCeilWidth_size {q : ℚ} {w : ℕ} (hq : 0 < q) (hw : ratBits q ≤ w) :
    (scalarCeilWidth q).size ≤ (w + 1) / 2 + 1 := by
  rw [← width_eq hq, width_def, Nat.size_pow]
  exact Nat.succ_le_succ (widthShift_le hw)

/-- Endpoints use only integer division, negation and a radius translation. -/
def lower (c : ℚ) (r : ℕ) : ℤ := -(-c.num / (c.den : ℤ)) - r

def upper (c : ℚ) (r : ℕ) : ℤ := c.num / (c.den : ℤ) + r

/-- Nearest integer with the lower integer winning either signed half tie. -/
def nearest (c : ℚ) : ℤ := -(((-2 * c.num) / (c.den : ℤ) + 1) / 2)

theorem lower_eq (c : ℚ) (b T : ℕ) :
    lower c (scalarRadius b T) = scalarWindowLo (.shifted c) b T := by
  rw [scalarWindowLo, ScalarDomain.center, Int.ceil_sub_natCast, Rat.ceil_def', lower]

theorem upper_eq (c : ℚ) (b T : ℕ) :
    upper c (scalarRadius b T) = scalarWindowHi (.shifted c) b T := by
  rw [scalarWindowHi, ScalarDomain.center, Int.floor_add_natCast, Rat.floor_def', upper]

theorem nearest_eq (c : ℚ) : nearest c = (ScalarDomain.shifted c).mode := by
  have h : 2 * -c = (((-2 * c.num : ℤ) : ℚ) / c.den) := by
    push_cast
    rw [mul_div_assoc, Rat.num_div_den]
    ring
  rw [ScalarDomain.mode, round_eq_div, h, Rat.floor_intCast_div_natCast, nearest]

end CVPRelease.ScalarBounds
