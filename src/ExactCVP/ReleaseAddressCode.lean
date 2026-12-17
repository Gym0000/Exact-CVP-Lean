import ExactCVP.ReleaseAddressCore

/-!
# Relocation instructions and their charges

The constant address is doubled when the list is built. The physical base
and every dynamic pointer are read at run time. The charge functions name
the costs of the executed instructions. Only the nonpositive path pays
for the zero constant.
-/

namespace CVPRelease.Address

open LinftySVP.Algorithm CVPRelease.Guest

/-- Write a physical direct address to register r. -/
def directAt (r i : ℕ) : Program :=
  [.const r (↑(2 * i : ℕ)), .add r 220 r]

/-- Set up the destination of a direct guest write. -/
def directDest (i : ℕ) : Program := directAt 223 i

/-- Read a direct guest operand through the scratch register. -/
def readDirect (r i : ℕ) : Program :=
  directAt 225 i ++ [.load r 225]

/-- Double a signed operand in 226. On the nonpositive path the constant
instruction replaces the doubled value by zero before adding the base. -/
def indirectAt (pc r : ℕ) : Program :=
  [.add r 226 226, .jmpPos 226 (pc + 3), .const r 0, .add r 220 r]

/-- Store-address calculation with the signed pointer already in 226. -/
def indirectDest (pc : ℕ) : Program := indirectAt pc 223

/-- Read the pointer in guest cell i, then read through it into 224.
Register 223 is untouched. -/
def indirectLoad (pc i : ℕ) : Program :=
  readDirect 226 i ++ indirectAt (pc + 3) 225 ++ [.load 224 225]

/-- Prepare both input registers of the journal writer for guest load d i. -/
def prepareLoad (pc d i : ℕ) : Program :=
  indirectLoad pc i ++ directDest d

/-- Prepare both input registers of the journal writer for guest store i b.
The direct read of b goes straight into 224, leaving 227 available. -/
def prepareStore (pc i b : ℕ) : Program :=
  readDirect 226 i ++ indirectDest (pc + 3) ++ readDirect 224 b

theorem directAt_length (r i : ℕ) : (directAt r i).length = 2 := rfl
theorem directDest_length (i : ℕ) : (directDest i).length = 2 := rfl
theorem readDirect_length (r i : ℕ) : (readDirect r i).length = 3 := rfl
theorem indirectAt_length (pc r : ℕ) : (indirectAt pc r).length = 4 := rfl
theorem indirectDest_length (pc : ℕ) : (indirectDest pc).length = 4 := rfl
theorem indirectLoad_length (pc i : ℕ) : (indirectLoad pc i).length = 8 := rfl
theorem prepareLoad_length (pc d i : ℕ) : (prepareLoad pc d i).length = 10 := rfl
theorem prepareStore_length (pc i b : ℕ) : (prepareStore pc i b).length = 10 := rfl

/-- The positive branch skips the zero constant but still lands at pc + 4
after the final addition. -/
def indirectFuel (p : ℤ) : ℕ := if 0 < p then 3 else 4

def directCost (F i : ℕ) : ℕ :=
  9 + addressBits (2 * i) + (25 + addressBits F + addressBits (2 * i))

def fetchCost (F a : ℕ) (v : ℤ) : ℕ :=
  17 + addressBits (data F a) + bits v

def readCost (F i : ℕ) (v : ℤ) : ℕ :=
  directCost F i + fetchCost F i v

def indirectCost (F pc : ℕ) (p : ℤ) : ℕ :=
  25 + bits p + bits p + (9 + addressBits (pc + 3) + bits p) +
    (if 0 < p then 0 else 9) + (25 + addressBits F + addressBits (2 * p.toNat))

def indirectLoadCost (F pc i : ℕ) (p v : ℤ) : ℕ :=
  readCost F i p + indirectCost F (pc + 3) p + fetchCost F p.toNat v

def prepareLoadCost (F pc d i : ℕ) (p v : ℤ) : ℕ :=
  indirectLoadCost F pc i p v + directCost F d

def prepareStoreCost (F pc i b : ℕ) (p v : ℤ) : ℕ :=
  readCost F i p + indirectCost F (pc + 3) p + readCost F b v

theorem cast_bits (a : ℕ) : bits (a : ℤ) = addressBits a := rfl

theorem double_bits (a : ℕ) : addressBits (2 * a) ≤ addressBits a + 1 := by
  rw [two_mul, ← cast_bits, Nat.cast_add]
  exact bits_add_bound _ _ (L := addressBits a) le_rfl le_rfl

theorem data_bits (F a : ℕ) : addressBits (data F a) ≤ addressBits F + addressBits a + 2 := by
  unfold data
  rw [← cast_bits, Nat.cast_add]
  exact bits_add_bound _ _ (L := addressBits F + addressBits a + 1)
    (by rw [cast_bits]; omega) (by rw [cast_bits]; have := double_bits a; omega)

theorem target_bits (pc : ℕ) : addressBits (pc + 6) ≤ addressBits pc + 4 := by
  rw [← cast_bits, Nat.cast_add]
  exact bits_add_bound _ _ (L := addressBits pc + 3) (by rw [cast_bits]; omega)
    (by change 3 ≤ addressBits pc + 3; omega)

theorem directCost_le (F i : ℕ) :
    directCost F i ≤ 36 + addressBits F + 2 * addressBits i := by
  unfold directCost
  have := double_bits i
  omega

theorem fetchCost_le (F a : ℕ) (v : ℤ) :
    fetchCost F a v ≤ 19 + addressBits F + addressBits a + bits v := by
  unfold fetchCost
  have := data_bits F a
  omega

theorem readCost_le (F i : ℕ) (v : ℤ) :
    readCost F i v ≤ 55 + 2 * addressBits F + 3 * addressBits i + bits v := by
  unfold readCost
  have := directCost_le F i
  have := fetchCost_le F i v
  omega

theorem indirectCost_le (F pc : ℕ) (p : ℤ) :
    indirectCost F pc p ≤ 69 + addressBits F + addressBits (pc + 3) + 4 * bits p := by
  unfold indirectCost
  have := double_bits p.toNat
  have := pointer_bits_bound p
  split <;> omega

theorem indirectLoadCost_le (F pc i : ℕ) (p v : ℤ) :
    indirectLoadCost F pc i p v ≤ 143 + 4 * addressBits F + addressBits (pc + 6) +
      3 * addressBits i + 6 * bits p + bits v := by
  unfold indirectLoadCost
  have := readCost_le F i p
  have hi := indirectCost_le F (pc + 3) p
  rw [show pc + 3 + 3 = pc + 6 from rfl] at hi
  have := fetchCost_le F p.toNat v
  have := pointer_bits_bound p
  omega

theorem prepareLoadCost_le (F pc d i : ℕ) (p v : ℤ) :
    prepareLoadCost F pc d i p v ≤ 183 + 5 * addressBits F + addressBits pc +
      2 * addressBits d + 3 * addressBits i + 6 * bits p + bits v := by
  unfold prepareLoadCost
  have := indirectLoadCost_le F pc i p v
  have := directCost_le F d
  have := target_bits pc
  omega

theorem prepareStoreCost_le (F pc i b : ℕ) (p v : ℤ) :
    prepareStoreCost F pc i b p v ≤ 183 + 5 * addressBits F + addressBits pc +
      3 * addressBits i + 3 * addressBits b + 5 * bits p + bits v := by
  unfold prepareStoreCost
  have := readCost_le F i p
  have hi := indirectCost_le F (pc + 3) p
  rw [show pc + 3 + 3 = pc + 6 from rfl] at hi
  have := readCost_le F b v
  have := target_bits pc
  omega

end CVPRelease.Address
