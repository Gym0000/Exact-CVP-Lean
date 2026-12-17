module

public import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticNat

@[expose] public section


/-!
# Counting Euclidean remainder steps

## Modelling notes

This module counts Euclidean remainder steps. The theorem `gcdIterations_le_size`
bounds their number by twice the bit length of the second operand.

Appendix C.1.1 contains no numbered Euclidean-algorithm lemma. The supporting
docstrings quote its computational model without assigning a new lemma number.
-/

noncomputable section

namespace FasterSVP.GDD26.Lib.Binary

open WordRAM WordRAM.Compose

/-- Number of nonzero-divisor iterations of Euclid's algorithm. -/
def gcdIterations (a b : ℕ) : ℕ :=
  if hb : b = 0 then 0 else gcdIterations b (a % b) + 1
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero hb)

/-- Appendix C.1.1: "Every loop, list, dictionary, numerical call, and work
counter has a deterministic cap."
Zero divisors terminate the Euclidean loop immediately. -/
@[simp] theorem gcdIterations_zero (a : ℕ) : gcdIterations a 0 = 0 := by
  rw [gcdIterations]
  simp

/-- Appendix C.1.1: "Multiword arithmetic is charged."
One nonzero-divisor iteration reduces the pair to its divisor and remainder. -/
theorem gcdIterations_step (a b : ℕ) (hb : b ≠ 0) :
    gcdIterations a b = gcdIterations b (a % b) + 1 := by
  rw [gcdIterations]
  simp [hb]

/-- Appendix C.1.1: "Every loop, list, dictionary, numerical call, and work
counter has a deterministic cap."
In at most two Euclidean iterations the divisor loses one binary digit. -/
theorem gcdIterations_le_twice (a b k : ℕ) (hb : b < 2 ^ k) :
    gcdIterations a b ≤ 2 * k := by
  induction k generalizing a b with
  | zero =>
      have : b = 0 := by simpa using hb
      simp [this]
  | succ k ih =>
      by_cases hb0 : b = 0
      · simp [hb0]
      rw [gcdIterations_step a b hb0]
      by_cases hc : a % b < 2 ^ k
      · have hi := ih b (a % b) hc
        omega
      · have hc0 : a % b ≠ 0 := by
          omega
        have hcb : a % b < b := Nat.mod_lt _ (Nat.pos_of_ne_zero hb0)
        have hd : b % (a % b) < 2 ^ k := by
          rw [Nat.mod_eq_sub_mod (by omega : b ≥ a % b)]
          rw [Nat.mod_eq_of_lt (by
            rw [Nat.pow_succ] at hb
            omega : b - a % b < a % b)]
          rw [Nat.pow_succ] at hb
          omega
        rw [gcdIterations_step b (a % b) hc0]
        have hi := ih (a % b) (b % (a % b)) hd
        omega

/-- Appendix C.1.1: "Every loop, list, dictionary, numerical call, and work
counter has a deterministic cap."
Euclid's loop has at most twice the second operand's binary length many iterations. -/
theorem gcdIterations_le_size (a b : ℕ) : gcdIterations a b ≤ 2 * b.size :=
  gcdIterations_le_twice a b b.size (Nat.lt_size_self b)

end FasterSVP.GDD26.Lib.Binary
