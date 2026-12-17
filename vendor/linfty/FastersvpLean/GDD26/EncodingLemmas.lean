module

public import FastersvpLean.GDD26.Problem

@[expose] public section


/-!
# Unique decoding of the GDD26 encodings

These lemmas support the checkability of the paper's guarantee in Theorem 1.3 (SVP):
"Every output is a nonzero vector of L." Decoding is unique, so an encoded rational vector
has an unambiguous value on which to check nonzeroness and lattice membership.

## Modelling notes

We use exactly the encodings and decoders of `Problem.lean`, including little-endian natural
digits, signed integers, canonical rational numerators and denominators, and row-major matrices.
All statements concern these exact encodings; arbitrary rational codes need not be canonical.
The paper has no numbered encoding lemmas: the results below are supporting formalization
lemmas for the quoted guarantee in Theorem 1.3, rather than translations of separate paper lemmas.
-/

namespace FasterSVP.GDD26

/-- Supporting Theorem 1.3 (SVP), "Every output is a nonzero vector of L."
The little-endian digits of a natural number recover that number. -/
theorem bitsToNat_bits (m : ℕ) : bitsToNat m.bits = m := by
  induction m using Nat.binaryRec' with
  | zero => simp [bitsToNat]
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    cases b <;> simp [bitsToNat, ih, Nat.bit, Nat.add_comm]

/-- Supporting Theorem 1.3 (SVP), "Every output is a nonzero vector of L."
Reading paired digits stops at their delimiter and preserves the suffix. -/
theorem decDigits_pairs (bs r : List Bool) :
    decDigits ((bs.flatMap fun b => [true, b]) ++ false :: r) = some (bs, r) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [decDigits, ih]

/-- Supporting Theorem 1.3 (SVP), "Every output is a nonzero vector of L."
A natural-number code decodes correctly in front of any suffix. -/
theorem decNat_encNat (m : ℕ) (r : List Bool) :
    decNat (encNat m ++ r) = some (m, r) := by
  simp [encNat, List.append_assoc, decNat, decDigits_pairs, bitsToNat_bits]

/-- Supporting Theorem 1.3 (SVP), "Every output is a nonzero vector of L."
A natural-number code has two bits per digit and one terminating bit. -/
theorem encNat_length (m : ℕ) : (encNat m).length = 2 * m.bits.length + 1 := by
  simp [encNat, List.length_flatMap, Nat.mul_comm]

/-- Supporting Theorem 1.3 (SVP), "Every output is a nonzero vector of L."
A vector's encoding length is the sum of its entry encoding lengths. -/
theorem length_encVec {n : ℕ} (v : Fin n → ℚ) :
    (encVec v).length = ∑ i, (encRat (v i)).length := by
  simp [encVec, List.length_flatten, List.map_ofFn, List.sum_ofFn]

end FasterSVP.GDD26
