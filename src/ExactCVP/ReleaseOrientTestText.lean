import ExactCVP.ReleaseBudgetGate

/-!
# A returning length test for the two-list search

Only the two original row counts enter the product. The machine divides the
rank by the schedule denominator and doubles from one, then branches on the
signed excess over the resulting power. The factor 512 is used only for the
separate meter output.
-/

namespace CVPRelease.OrientTest

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)

/-- The accumulator is in cell 22 on loop exit. The zero used for copying it
is written here, independently of the incoming scratch or loop counter. -/
def compareOps : Ops :=
  [.const r[23] 0, .add r[211] r[22] r[23],
   .const r[23] 512, .mul r[212] r[23] r[211],
   .mul r[27] r[203] r[204], .sub r[27] r[27] r[211]]

/-- A positive excess takes the dense branch. Zero takes the sparse branch. -/
def program : Text :=
  .seq (block BudgetGate.limitInit) (.seq BudgetGate.powerLoop
    (.seq (block compareOps) (BudgetGate.nonposBit r[210])))

theorem program_clean : coinFree (lowered program) = true := rfl

theorem program_size : (lowered program).size = 22 := rfl

/-- The budget gate's scratch bank, compiler control and three result words. -/
def writes : Finset ℕ := BudgetGate.scratch ∪ {210, 211, 212}

def exponent (c : Schedule) (n : ℕ) : ℕ := n - hot c n

def threshold (c : Schedule) (n : ℕ) : ℕ := 2 ^ exponent c n

/-- The width includes room for the entire product, even when both factors
are large. Cell 201 is preserved and is never an arithmetic operand. -/
def dataWidth (c : Schedule) (u v : ℕ) : ℕ :=
  max (Nat.size c.q) (Nat.size u + Nat.size v)

/-- The only entry conditions. No count, array pointer or scratch value
beyond these five words is required. -/
structure AtInput (c : Schedule) (n u v : ℕ) (m : Memory) : Prop where
  qpos : 0 < c.q
  rank : m 200 = (n : ℤ)
  h : m 201 = (c.h : ℤ)
  q : m 202 = (c.q : ℤ)
  left : m 203 = (u : ℤ)
  right : m 204 = (v : ℤ)

/-- Postcondition on the actual returning memory. The signed excess is
retained as a witness to the branch, including negative values. -/
structure Output (c : Schedule) (n u v : ℕ) (m y : Memory) : Prop extends AtInput c n u v y where
  bit : y 210 = ((decide (u * v ≤ threshold c n)).toNat : ℤ)
  power : y 211 = (threshold c n : ℤ)
  limit : y 212 = (Meter.limit c n : ℤ)
  excess : y 27 = ((u * v : ℕ) : ℤ) - (threshold c n : ℤ)
  frame : SameOutside writes m y

variable {c : Schedule} {n u v : ℕ} {m y : Memory}

theorem exponent_le (c : Schedule) (n : ℕ) : exponent c n ≤ n := Nat.sub_le ..

theorem threshold_mul (c : Schedule) (n : ℕ) :
    threshold c n * 2 ^ hot c n = 2 ^ n := by
  have le : hot c n ≤ n := Nat.div_le_self ..
  rw [threshold, exponent, ← pow_add, Nat.sub_add_cancel le]

/-- Cancellation uses a strictly positive power, even when the rank is zero. -/
theorem sparse_iff (c : Schedule) (n u v : ℕ) :
    u * v ≤ threshold c n ↔ u * v * 2 ^ hot c n ≤ 2 ^ n := by
  rw [← threshold_mul c n, Nat.mul_le_mul_right_iff (Nat.two_pow_pos _)]

theorem AtInput.frame (i : AtInput c n u v m) (fr : SameOutside writes m y) :
    AtInput c n u v y := by
  refine ⟨i.qpos, (fr _ ?_).trans i.rank, (fr _ ?_).trans i.h,
    (fr _ ?_).trans i.q, (fr _ ?_).trans i.left, (fr _ ?_).trans i.right⟩ <;>
    simp [writes, BudgetGate.scratch]

theorem Output.sparse (out : Output c n u v m y) :
    y 210 = 1 ↔ u * v * 2 ^ hot c n ≤ 2 ^ n := by
  rw [out.bit, ← sparse_iff]
  by_cases h : u * v ≤ threshold c n <;> simp [h]

theorem Output.dense (out : Output c n u v m y) :
    y 210 = 0 ↔ 2 ^ n < u * v * 2 ^ hot c n := by
  rw [out.bit, ← not_le, ← sparse_iff]
  by_cases h : u * v ≤ threshold c n <;> simp [h]

theorem Output.physical (out : Output c n u v m y) :
    y 27 = y 203 * y 204 - y 211 ∧ y 212 = 512 * y 211 ∧
    (y 210 = 1 ↔ y 27 ≤ 0) ∧ (y 210 = 0 ↔ 0 < y 27) := by
  rw [out.excess, out.left, out.right, out.power, out.limit, out.sparse, out.dense,
    ← sparse_iff, ← not_le, ← sparse_iff]
  have cap : Meter.limit c n = 512 * threshold c n := rfl
  rw [cap, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  exact ⟨rfl, rfl, by omega, by omega⟩

theorem Output.above (out : Output c n u v m y) (a : ℕ) (high : 256 < a) :
    y a = m a := by
  apply out.frame
  simp [writes, BudgetGate.scratch]
  omega

/-- Any number of read-only buffers may overlap each other. -/
theorem Output.array (out : Output c n u v m y) {p : ℕ} {xs : List ℤ}
    (high : 256 < p) (src : WordsAt m p xs) : WordsAt y p xs := by
  intro i
  exact (out.above _ (by omega)).trans (src i)

#print axioms compareOps
#print axioms program
#print axioms program_clean
#print axioms program_size
#print axioms sparse_iff
#print axioms Output.physical
#print axioms Output.array

end CVPRelease.OrientTest
