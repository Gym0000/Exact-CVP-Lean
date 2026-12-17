module

public import CvprVendor.GDD26.Problem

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

namespace CvprFasterSVP.GDD26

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
An integer code decodes correctly in front of any suffix. -/
theorem decInt_encInt (z : ℤ) (r : List Bool) :
    decInt (encInt z ++ r) = some (z, r) := by
  by_cases hz : z < 0
  · simp [encInt, decInt, decNat_encNat, hz,
      Int.ofNat_natAbs_of_nonpos (le_of_lt hz)]
  · simp [encInt, decInt, decNat_encNat, hz,
      Int.natAbs_of_nonneg (le_of_not_gt hz)]

/-- Supporting Theorem 1.3 (SVP), "Every output is a nonzero vector of L."
A rational code decodes correctly in front of any suffix. -/
theorem decRat_encRat (q : ℚ) (r : List Bool) :
    decRat (encRat q ++ r) = some (q, r) := by
  simp [encRat, List.append_assoc, decRat, decInt_encInt, decNat_encNat, Rat.num_div_den]

/-- Supporting Theorem 1.3 (SVP), "Every output is a nonzero vector of L."
Decoding a vector's entries preserves their order and any following suffix. -/
theorem decRats_encVec {n : ℕ} (v : Fin n → ℚ) (r : List Bool) :
    decRats n (encVec v ++ r) = some (List.ofFn v, r) := by
  induction n generalizing r with
  | zero => simp [encVec, decRats]
  | succ n ih =>
    simp only [encVec, List.ofFn_succ, List.flatten_cons, List.append_assoc]
    rw [decRats, decRat_encRat]
    have ht := ih (fun i => v i.succ) r
    rw [encVec] at ht
    simp [ht]

/-- Supporting Theorem 1.3 (SVP), "Every output is a nonzero vector of L."
The complete vector decoder is a left inverse of vector encoding. -/
theorem decodeVec_encVec {n : ℕ} (v : Fin n → ℚ) :
    decodeVec n (encVec v) = some v := by
  have h := decRats_encVec v []
  simp only [List.append_nil] at h
  simp [decodeVec, h]

/-- Supporting Theorem 1.3 (SVP), "Every output is a nonzero vector of L."
A natural-number code has two bits per digit and one terminating bit. -/
theorem encNat_length (m : ℕ) : (encNat m).length = 2 * m.bits.length + 1 := by
  simp [encNat, List.length_flatMap, Nat.mul_comm]

/-- Supporting Theorem 1.3 (SVP), "Every output is a nonzero vector of L."
A vector's encoding length is the sum of its entry encoding lengths. -/
theorem length_encVec {n : ℕ} (v : Fin n → ℚ) :
    (encVec v).length = ∑ i, (encRat (v i)).length := by
  simp [encVec, List.length_flatten, List.map_ofFn, List.sum_ofFn]

/-- Supporting Theorem 1.3 (SVP), "Every output is a nonzero vector of L."
The binary input length is at least the number of matrix entries. -/
theorem size_ge {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) : m * d ≤ size A := by
  have hr (q : ℚ) : 1 ≤ (encRat q).length := by
    simp only [encRat, encInt, List.length_append, List.length_cons]
    omega
  have hv (v : Fin d → ℚ) : d ≤ (encVec v).length := by
    rw [length_encVec]
    calc
      d = ∑ _i : Fin d, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hr (v i))
  have hrows : m * d ≤ ∑ i : Fin m, (encVec (A i)).length := by
    calc
      m * d = ∑ _i : Fin m, d := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hv (A i))
  have hsize : size A = (encNat m).length + (encNat d).length +
      ∑ i : Fin m, (encVec (A i)).length := by
    simp [size, encMat, List.sum_ofFn, Nat.add_assoc]
  omega

end CvprFasterSVP.GDD26
