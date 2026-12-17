import ExactCVP.ReleaseSamplingABI

/-!
# Physical binary counters

Register 20 is consumed. Register 21 is initialized by the text itself.
Register 22 holds literals and 256 belongs to the compiler. The guard
reads a data word, so there is no address-space bound on the loop count.
-/

namespace CVPRelease.Setup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- The complete footprint, including the unconditional transfers. -/
def loopWrites : Finset ℕ := {20, 21, 22, 256}

def halveOps : Ops :=
  [.const r[22] 2, .ediv r[20] r[20] r[22],
   .const r[22] 1, .add r[21] r[21] r[22]]

def doubleOps : Ops :=
  [.const r[22] 1, .sub r[20] r[20] r[22], .add r[21] r[21] r[21]]

/-- Count positive successive quotients by two, starting with the input. -/
def sizeText : Text :=
  .seq (.atom (.const r[21] 0)) (.whilePos r[20] (block halveOps))

/-- Start at one, then double once per unit of the exponent. -/
def powText : Text :=
  .seq (.atom (.const r[21] 1)) (.whilePos r[20] (block doubleOps))

theorem size_half {x : ℕ} (pos : 0 < x) : (x / 2).size + 1 = x.size := by
  apply eq_of_forall_ge_iff
  intro k
  cases k with
  | zero => have := Nat.size_pos.mpr pos; omega
  | succ k =>
    rw [Nat.succ_le_succ_iff, Nat.size_le, Nat.div_lt_iff_lt_mul (by decide),
      Nat.size_le, pow_succ]

theorem bits_nat (n : ℕ) : bits (n : ℤ) = n.size := rfl

theorem size_self (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

variable {W : Window} {m : Memory}

theorem halve_run {x a : ℕ} (room : 256 < W.hi) (large : 2 ≤ (W.env 0).width)
    (hx : x.size ≤ (W.env 0).width) (ha : a.size ≤ (W.env 0).width)
    (vx : m 20 = (x : ℤ)) (va : m 21 = (a : ℤ)) :
    Runs W (block halveOps) m 4 loopWrites
      (fun u => u 20 = ((x / 2 : ℕ) : ℤ) ∧ u 21 = ((a + 1 : ℕ) : ℤ)) := by
  have one : bits (1 : ℤ) ≤ (W.env 0).width := (show bits (1 : ℤ) ≤ 2 by decide).trans large
  have two : bits (2 : ℤ) ≤ (W.env 0).width := large
  refine Runs.block halveOps ?_ ?_ ?_
  · simp [halveOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, vx, va, addressBits, FasterSVP.RAM.bitsN, one, two]
    omega
  · simp [halveOps, writesIn, Named.Op.lower, Op.writeAddress, loopWrites]
  · simp [halveOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, vx, va]

theorem double_run {x a : ℕ} (room : 256 < W.hi) (large : 2 ≤ (W.env 0).width)
    (hx : (x + 1).size ≤ (W.env 0).width) (ha : a.size ≤ (W.env 0).width)
    (vx : m 20 = ((x + 1 : ℕ) : ℤ)) (va : m 21 = (a : ℤ)) :
    Runs W (block doubleOps) m 3 loopWrites
      (fun u => u 20 = (x : ℤ) ∧ u 21 = ((a * 2 : ℕ) : ℤ)) := by
  have one : bits (1 : ℤ) ≤ (W.env 0).width := (show bits (1 : ℤ) ≤ 2 by decide).trans large
  have hx' : bits ((x : ℤ) + 1) ≤ (W.env 0).width := by exact_mod_cast hx
  refine Runs.block doubleOps ?_ ?_ ?_
  · simp [doubleOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, vx, va, addressBits, FasterSVP.RAM.bitsN, one, hx']
    omega
  · simp [doubleOps, writesIn, Named.Op.lower, Op.writeAddress, loopWrites]
  · simp [doubleOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, vx, va, mul_two]

end CVPRelease.Setup
