import ExactCVP.ReleaseDigitRAMCode

/-! # Arithmetic and magnitude bounds for each physical intermediate -/

namespace CVPRelease.DigitRAM

open LinftySVP.Algorithm (bits)
open Tiny (window branches leafCount)
open MixedRadix (count_pos count_mono count_size codeBits)
open Backsolve (digits)

variable {n a i : ℕ}

/-- The value in register 24 on entry to position i. -/
def factor (i : ℕ) : ℤ := 1 + ((i % 2 : ℕ) : ℤ)

theorem toggle (i : ℕ) : 3 - factor i = factor (i+1) := by
  unfold factor
  omega

theorem factor_bits (i : ℕ) : bits (factor i) ≤ 2 := by
  have h : factor i = 1 ∨ factor i = 2 := by unfold factor; omega
  rcases h with h | h <;> rw [h] <;> decide

theorem scale (i : ℕ) : (window i : ℤ) * factor i = (window (i+1) : ℤ) := by
  simp only [window, Nat.pow_eq]
  by_cases even : i % 2 = 0
  · rw [show (i+1)/2 = i/2 by omega, show factor i = 1 by unfold factor; omega, mul_one]
  · rw [show (i+1)/2 = i/2 + 1 by omega, pow_succ,
      show factor i = 2 by unfold factor; omega, Nat.cast_mul, Nat.cast_ofNat]

theorem radix (i : ℕ) : (window i : ℤ) + window i + 1 = (branches i : ℤ) := by
  simp [branches, two_mul]

theorem next_count (i : ℕ) :
    ((window i : ℤ) + window i + 1) * leafCount i = (leafCount (i+1) : ℤ) := by
  rw [radix, leafCount, Nat.cast_mul]

theorem digit_eq (a : ℕ) (i : Fin n) :
    ((a : ℤ) % leafCount (i.val+1)) / leafCount i.val - window i.val = digits n a i := by
  rw [← Int.natCast_emod, ← Int.natCast_ediv]
  rfl

theorem branch_le (i : ℕ) : branches i ≤ leafCount (i+1) :=
  Nat.le_mul_of_pos_right _ (count_pos i)

theorem window_le (i : ℕ) : window i ≤ leafCount i := by
  cases i with
  | zero => exact le_rfl
  | succ i =>
    apply le_trans _ (branch_le i)
    have f : factor i = 1 ∨ factor i = 2 := by unfold factor; omega
    have h := scale i
    unfold branches
    rcases f with f | f <;> rw [f] at h <;> omega

theorem digit_abs (a : ℕ) (i : Fin n) : (digits n a i).natAbs ≤ window i.val := by
  have h := (MixedRadix.split_code (Nat.mod_lt a (count_pos (i.val+1)))).1
  unfold branches at h
  unfold digits
  generalize a % leafCount (i.val+1) / leafCount i.val = q at h ⊢
  omega

/-- Even out-of-range ordinals produce signed words of the local radius width. -/
theorem digit_bits (a : ℕ) (i : Fin n) : bits (digits n a i) ≤ i.val/2 + 1 :=
  (Nat.size_le_size (digit_abs a i)).trans (MixedRadix.window_size i.val).le

theorem count_bits (hi : i ≤ n) : bits (leafCount i : ℤ) ≤ codeBits n :=
  (Nat.size_le_size (count_mono hi)).trans (count_size n)

theorem radius_bits (hi : i ≤ n) : bits (window i : ℤ) ≤ codeBits n :=
  (Nat.size_le_size (window_le i)).trans (count_bits hi)

/-- No product of the ordinal with the running modulus is required.
Both divisors are positive and every radix intermediate fits the count budget. -/
structure Arithmetic (a : ℕ) (i : Fin n) : Prop where
  positive : 0 < leafCount i.val ∧ 0 < leafCount (i.val+1)
  radius : bits (window i.val : ℤ) ≤ codeBits n
  twice : bits ((window i.val : ℤ) + window i.val) ≤ codeBits n
  base : bits ((window i.val : ℤ) + window i.val + 1) ≤ codeBits n
  denom : bits (leafCount i.val : ℤ) ≤ codeBits n
  modulus : bits (leafCount (i.val+1) : ℤ) ≤ codeBits n
  residue : bits ((a : ℤ) % leafCount (i.val+1)) ≤ codeBits n
  quotient : bits (((a : ℤ) % leafCount (i.val+1)) / leafCount i.val) ≤ codeBits n
  signed : bits (digits n a i) ≤ codeBits n
  scaled : bits ((window i.val : ℤ) * factor i.val) ≤ codeBits n

theorem arithmetic (a : ℕ) (i : Fin n) : Arithmetic a i := by
  have radixSize : (branches i.val).size ≤ codeBits n :=
    (Nat.size_le_size (branch_le i.val)).trans (count_bits i.isLt)
  have small := Nat.mod_lt a (count_pos (i.val+1))
  refine ⟨⟨count_pos _, count_pos _⟩, radius_bits i.isLt.le, ?_, ?_, count_bits i.isLt.le,
    count_bits i.isLt, ?_, ?_, (Nat.size_le_size (digit_abs a i)).trans (radius_bits i.isLt.le),
    by rw [scale]; exact radius_bits i.isLt⟩
  · rw [← Nat.cast_add]
    exact (Nat.size_le_size (show window i.val + window i.val ≤ branches i.val by
      unfold branches; omega)).trans radixSize
  · rw [radix]
    exact radixSize
  · rw [← Int.natCast_emod]
    exact (Nat.size_le_size small.le).trans (count_bits i.isLt)
  · rw [← Int.natCast_emod, ← Int.natCast_ediv]
    exact (Nat.size_le_size (MixedRadix.split_code small).1.le).trans radixSize

theorem count_dvd (hi : i ≤ n) : leafCount i ∣ leafCount n := by
  induction n, hi using Nat.le_induction with
  | base => exact dvd_refl _
  | succ k _ ih => exact ih.trans (dvd_mul_left ..)

/-- Reducing at the returned enumeration bound preserves all digits. -/
theorem digits_mod (n a : ℕ) : digits n (a % leafCount n) = digits n a := by
  funext i
  unfold digits
  rw [Nat.mod_mod_of_dvd _ (count_dvd i.isLt)]

/-- Equal digit arrays identify exactly the same residue, including for
rank zero. Thus all ordinals below the bound have distinct offset vectors. -/
theorem digits_eq_iff (n a b : ℕ) :
    digits n a = digits n b ↔ a % leafCount n = b % leafCount n := by
  constructor
  · intro eq
    suffices ∀ k ≤ n, a % leafCount k = b % leafCount k from this n le_rfl
    intro k hk
    induction k with
    | zero => simp [leafCount, Nat.mod_one]
    | succ k ih =>
      have word := congrFun eq ⟨k, hk⟩
      simp only [digits, sub_left_inj, Int.natCast_inj] at word
      have split (u : ℕ) :
          u % leafCount (k+1) / leafCount k * leafCount k + u % leafCount k =
            u % leafCount (k+1) := by
        have e := Nat.div_add_mod' (u % leafCount (k+1)) (leafCount k)
        rwa [Nat.mod_mod_of_dvd _ (count_dvd (Nat.le_succ k))] at e
      exact (split a).symm.trans (by rw [word, ih (by omega), split])
  · intro eq
    rw [← digits_mod n a, ← digits_mod n b, eq]

theorem zero_digit (i : Fin n) : digits n 0 i = -(window i.val : ℤ) := by
  simp [digits]

theorem width_valid (ha : a < leafCount n) : width n a = codeBits n :=
  max_eq_left ((Nat.size_le_size ha.le).trans (count_size n))

#print axioms factor
#print axioms scale
#print axioms arithmetic
#print axioms digits_mod
#print axioms digits_eq_iff
#print axioms width_valid

end CVPRelease.DigitRAM
