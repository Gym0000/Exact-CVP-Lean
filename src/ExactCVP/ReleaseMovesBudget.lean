import ExactCVP.ReleaseMovesCenters

/-!
# Integer parameters of the movement sampler

The public height is computed from field lengths, without constructing the
bit string. The padded bin count is a shift by the bit length of the height.
-/

namespace CVPRelease.Moves

/-- Number of binary digits, with no payload for zero. -/
def bits (a : ℕ) : ℕ := if a = 0 then 0 else a.log2 + 1

theorem bits_eq (a : ℕ) : bits a = a.size := by
  unfold bits
  split
  · subst a
    rfl
  · rename_i h
    exact Nat.le_antisymm (Nat.lt_size.mpr (Nat.log2_self_le h))
      (Nat.size_le.mpr Nat.lt_log2_self)

theorem bits_eq_clog (a : ℕ) : bits a = Nat.clog 2 (a+1) := by
  rw [bits_eq]
  apply Nat.le_antisymm
  · exact Nat.size_le.mpr (Nat.le_pow_clog (by decide) _)
  · exact Nat.clog_le_of_le_pow (Nat.lt_size_self _)

/-- Sum a finite family using the natural addition operation directly. -/
def sumNat {n : ℕ} (f : Fin n → ℕ) : ℕ := (List.ofFn f).foldr Nat.add 0

theorem sumNat_eq {n : ℕ} (f : Fin n → ℕ) : sumNat f = ∑ i, f i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih, sumNat, List.ofFn_succ, List.foldr_cons]
    rfl

/-- Public height computed using only natural operations and the input fields. -/
def height {m n : ℕ} (A : Spec.Basis m n) (u : ℕ) : ℕ :=
  let L := 2 * (bits m + bits n) + 4 +
    (sumNat fun i => sumNat fun j => Wire.fractionLength (A i j))
  n * (L + u + 2)

theorem height_eq {m n : ℕ} (A : Spec.Basis m n) (u : ℕ) :
    height A u = Weak.height A u := by
  simp only [height, Weak.height, Rect.ballExponent, Wire.svpBits_length,
    sumNat_eq, bits_eq]

/-- Number of trials per unit of the confidence exponent. -/
def blockSize (H d : ℕ) : ℕ :=
  let bins := Nat.pow 2 (bits H)
  9437184 * (H+17) * (bins * bins) * Nat.pow 2 (132*d+1)

theorem blockSize_eq (H d : ℕ) :
    blockSize H d = Weak.tax H * 2^(132*d+1) := by
  rw [blockSize, bits_eq_clog, Weak.tax, Range.binCount, sq]
  rfl

/-- The two spare units permit simultaneous guarantees for several prefixes. -/
def repetitions (H d k : ℕ) : ℕ := blockSize H d * (H+k+2)

theorem repetitions_eq (H d k : ℕ) :
    repetitions H d k = Weak.tax H * 2^(132*d+1) * (H+k+2) := by
  rw [repetitions, blockSize_eq]

theorem repetitions_mono (H k : ℕ) {a b : ℕ} (hab : a ≤ b) :
    repetitions H a k ≤ repetitions H b k := by
  rw [repetitions_eq, repetitions_eq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (by omega)))

end CVPRelease.Moves
