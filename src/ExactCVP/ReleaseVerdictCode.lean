import ExactCVP.ReleaseInvoke
import ExactCVP.ReleaseVote
import ExactCVP.ReleaseClear
import ExactCVP.ReleaseAddress

/-!
# Reading a signed one-bit reply

The two direct operands are fetched unconditionally. A fixed straight-line
block then tests the two exact integer equalities. Its only divisions have
numerator one, and the last multiplication combines two bits. This permits
a library text without any write to the compiler's control cell.
-/

namespace CVPRelease.Verdict

open LinftySVP.Algorithm Guest

/-- Machine representation of a decision bit. -/
def word (b : Bool) : ℤ := if b then 1 else 0

/-- The comparison with c uses the immediate k = 3*c - 1. -/
def probe (z k : ℤ) : ℤ := 1 / (3 * z - k)

theorem probe_eq (z c : ℤ) : probe z (3*c - 1) = if z = c then 1 else 0 := by
  unfold probe
  split
  · rename_i h
    rw [show 3*z - (3*c - 1) = 1 by omega]
    decide
  · apply Int.ediv_eq_zero_of_lt_abs (by decide)
    rw [lt_abs]
    omega

/-- This includes every negative or oversized header and every invalid tag.
The two divisors are congruent to one modulo three, so neither can be zero. -/
theorem probe_product (x y : ℤ) :
    probe x 2 * probe y 5 = word (Vote.observeCells x y) := by
  have hx : probe x 2 = if x = 1 then 1 else 0 := probe_eq x 1
  have hy : probe y 5 = if y = 2 then 1 else 0 := probe_eq y 2
  rw [hx, hy]
  by_cases a : x = 1 <;> by_cases b : y = 2 <;> simp [a, b, word, Vote.observeCells]

/-- Register 225 is reused for the two physical addresses. -/
def fetch : Program := Address.readDirect 226 0 ++ Address.readDirect 227 1

/-- Keep both signed operands in 226 and 227. Only the two indicators
participate in the final product. -/
def compareCode : Program :=
  [.const 223 3, .const 224 2, .mul 228 223 226, .sub 228 228 224, .ediv 228 222 228,
   .const 224 5, .mul 229 223 227, .sub 229 229 224, .ediv 229 222 229, .mul 229 228 229]

def readback : Program := fetch ++ compareCode

theorem fetch_length : fetch.length = 6 := rfl
theorem compare_length : compareCode.length = 10 := rfl
theorem readback_length : readback.length = 16 := rfl

/-- The cleanup loop is assembled at its own absolute PC. -/
def code (pc : ℕ) : Program := readback ++ Clear.code (pc + readback.length)

theorem code_length (pc : ℕ) : (code pc).length = 27 := rfl

def readWrites : Finset ℕ := {223, 224, 225, 226, 227, 228, 229}

/-- Exact cost of one scale, subtraction and division, with the literal
already in register 224. The multiplier is the fixed two-bit number 3. -/
def probeCost (z k : ℤ) : ℕ :=
  (25 + 3 * (bits z + 1)) + (25 + bits (3*z) + bits k) +
  (25 + 2 * (bits (3*z - k) + 1))

/-- Include the three constant instructions and the charged Boolean product. -/
def compareCost (x y : ℤ) : ℕ :=
  11 + 11 + probeCost x 2 + 12 + probeCost y 5 +
    (25 + (bits (probe x 2) + 1) * (bits (probe y 5) + 1))

def readCost (F : ℕ) (x y : ℤ) : ℕ :=
  Address.readCost F 0 x + Address.readCost F 1 y + compareCost x y

theorem probeCost_le (z k : ℤ) (hk : bits k ≤ 3) :
    probeCost z k ≤ 93 + 6 * bits z := by
  have mul : bits (3*z) ≤ 2 + bits z := bits_mul_bound 3 z
  have sub := bits_sub_bound (3*z) k (L := 3 + bits z) (by omega) (by omega)
  unfold probeCost
  omega

theorem compareCost_le (x y : ℤ) :
    compareCost x y ≤ 249 + 6 * (bits x + bits y) := by
  have px : bits (probe x 2) ≤ 1 := Nat.size_le_size (Int.natAbs_ediv_le_natAbs 1 _)
  have py : bits (probe y 5) ≤ 1 := Nat.size_le_size (Int.natAbs_ediv_le_natAbs 1 _)
  have prod : (bits (probe x 2) + 1) * (bits (probe y 5) + 1) ≤ 2 * 2 :=
    Nat.mul_le_mul (Nat.succ_le_succ px) (Nat.succ_le_succ py)
  have cx := probeCost_le x 2 (by decide)
  have cy := probeCost_le y 5 (by decide)
  unfold compareCost
  omega

/-- The readback has no transfers. Only the subsequent loop pays for PC bits. -/
def readBudget (F : ℕ) (x y : ℤ) : ℕ :=
  362 + 4 * addressBits F + 7 * (bits x + bits y)

theorem readCost_le (F : ℕ) (x y : ℤ) : readCost F x y ≤ readBudget F x y := by
  have hx := Address.readCost_le F 0 x
  have hy := Address.readCost_le F 1 y
  rw [show addressBits 0 = 0 from rfl] at hx
  rw [show addressBits 1 = 1 from rfl] at hy
  have := compareCost_le x y
  unfold readCost readBudget
  omega

theorem placed_code (before after : Program) :
    Placed (before ++ code before.length ++ after) before.length (code before.length) := by
  intro j hj
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

#print axioms readback
#print axioms code
#print axioms probe_product
#print axioms readCost_le

end CVPRelease.Verdict
