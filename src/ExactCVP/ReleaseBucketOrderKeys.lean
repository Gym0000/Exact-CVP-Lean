import ExactCVP.ReleaseBucketOrderStable

/-!
# From integer coefficients to the two physical bucket IDs

The pilot stores one bit per integer coordinate. The tile join instead
tests the parity of an integer sum. The conversion below also accounts
for the polarity of the tests and the affine offset on the right.
-/

namespace CVPRelease.BucketOrder

open Spec (Coeff)
open CVP.BinaryFiber (Bit)
open CVP.Recombination (Draw)
open Pilot Pilot.Connecting

variable {n k : ℕ}

/-- Parity of each original coefficient, using Euclidean remainders also
for negative integers. -/
def parity (a : Coeff n) : Fin n → Bool :=
  fun j => decide (a j % 2 = 1)

/-- The pilot request retains every position in the source list. The two
draw fields use the Boolean representatives of their binary entries. -/
def input (φ : Draw k n) (xs : List (Coeff n)) (q : List Bool) : R.Input xs.length n k :=
  ⟨q, fun i => decide ((φ.2 i).val = 1), fun i j => decide ((φ.1 i j).val = 1),
    fun i => parity (xs.get i)⟩

private theorem bitBool_cast (z : ℤ) :
    bitBool (z : Bit) = decide (z % 2 = 1) := by
  change decide ((z : Bit).val = 1) = _
  rw [decide_eq_decide]
  have h : ((z : Bit).val : ℤ) = z % 2 := ZMod.val_intCast (n := 2) z
  omega

theorem parity_eq (a : Coeff n) :
    parity a = boolVec (fun j => (a j : Bit)) := by
  funext j
  exact (bitBool_cast (a j)).symm

/-- The executable request agrees with the pilot's vector and matrix
equivalences, applied directly to the draw and the coefficient residues. -/
theorem input_eq (φ : Draw k n) (xs : List (Coeff n)) (q : List Bool) :
    input φ xs q =
      ⟨q, boolVec φ.2, boolMatrix φ.1, fun i => boolVec (fun j => (xs.get i j : Bit))⟩ := by
  simp only [input, parity_eq]
  rfl

private theorem nonzero_digit (z : ℤ) :
    (!decide (z % 2 = 0)) = bitBool (z : Bit) := by
  rw [bitBool_cast]
  have h : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

private theorem bitBool_add : ∀ a b : Bit,
    bitBool (a + b) = bne (bitBool a) (bitBool b) := by decide

/-- A true left split is precisely a zero in the pilot's hash. -/
theorem left_digit (φ : Draw k n) (a : Coeff n) (i : Fin k) :
    (!TileRows.leftBit φ a i) = B.dot (boolMatrix φ.1 i) (parity a) := by
  rw [TileRows.leftBit, nonzero_digit, TileRows.hashDot_cast, parity_eq]
  exact (dot_eq (φ.1 i) _).symm

/-- Adding the offset before the integer test is Boolean xor on the digit. -/
theorem right_digit (φ : Draw k n) (a : Coeff n) (i : Fin k) :
    (!TileRows.rightBit φ a i) = bne (B.dot (boolMatrix φ.1 i) (parity a)) (boolVec φ.2 i) := by
  rw [TileRows.rightBit, nonzero_digit, Int.cast_add, Int.ofNat_eq_natCast,
    Int.cast_natCast, ZMod.natCast_zmod_val, bitBool_add, ← left_digit,
    TileRows.leftBit, nonzero_digit]
  rfl

/-- In coordinate order the generic key is exactly the full accumulator. -/
theorem key_finRange {α : Type} (f : α → Fin k → Bool) (x : α) :
    key f (List.finRange k) x = B.HashRAM.digits (fun i => !(f x i)) k := by
  rw [key, B.HashRAM.digits_full, List.ofFn_eq_map]

variable (φ : Draw k n) (xs : List (Coeff n)) (q : List Bool)

/-- The left table stores the big-endian ID of the left split path. -/
theorem f_eq_key (i : Fin xs.length) :
    (input φ xs q).f i = key (TileRows.leftBit φ) (List.finRange k) (xs.get i) := by
  simp only [key_finRange, left_digit]
  exact (B.HashRAM.digits_hash (boolMatrix φ.1) (parity (xs.get i))).symm

/-- The right table stores the ID of the right split path, including xor
with the packed offset. -/
theorem g_eq_key (i : Fin xs.length) :
    (input φ xs q).g i = key (TileRows.rightBit φ) (List.finRange k) (xs.get i) := by
  simp only [key_finRange, right_digit]
  exact (B.HashRAM.digits_masked (boolVec φ.2) (boolMatrix φ.1) (parity (xs.get i))).symm

#print axioms parity
#print axioms input
#print axioms bitBool_cast
#print axioms parity_eq
#print axioms input_eq
#print axioms nonzero_digit
#print axioms bitBool_add
#print axioms left_digit
#print axioms right_digit
#print axioms key_finRange
#print axioms f_eq_key
#print axioms g_eq_key

end CVPRelease.BucketOrder
