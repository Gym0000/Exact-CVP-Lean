import ExactCVP.ReleaseExpLoopPlacement

/-!
# Exact time formula in the logarithmic RAM model

The test and the two-instruction transfers pay for the bit lengths of
their actual jump destinations. The arithmetic prices include all three
direct addresses, the instruction overhead and both argument lengths.
-/

namespace CVPRelease.ExpLoop

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main
open Series

/-- The seven body instructions, in execution order. -/
def bodyCharge (u v : ℤ) (k : ℕ) (a : ExpSum) : ℕ :=
  let i := a.index + 1
  let t := v * i
  let f := a.power * u
  (16 + bits a.index + 1) +
  (19 + (bits v + 1) * (bits i + 1)) +
  (19 + (bits a.power + 1) * (bits u + 1)) +
  (16 + (bits a.num + 1) * (bits t + 1)) +
  (16 + bits (a.num * t) + bits f) +
  (16 + (bits a.den + 1) * (bits t + 1)) +
  (19 + addressBits k + bits i)

/-- The guard PC is the target of the back edge. -/
def iterationCharge (guardPC : ℕ) (u v : ℤ) (k i : ℕ) : ℕ :=
  (6 + addressBits (guardPC + 3) + addressBits (k-i)) +
  bodyCharge u v k (partialSum u v i) + (22 + addressBits guardPC)

/-- Initial six instructions and the first n positive tests with their bodies. -/
def headCharge (pc : ℕ) (u v : ℤ) (k n : ℕ) : ℕ :=
  53 + addressBits k + ∑ i ∈ Finset.range n, iterationCharge (pc+6) u v k i

def sumCharge (pc : ℕ) (u v : ℤ) (k : ℕ) : ℕ :=
  headCharge pc u v k k + (6 + addressBits (pc+9)) + (22 + addressBits (pc+18))

def totalCharge (pc : ℕ) (u v : ℤ) (k h : ℕ) : ℕ :=
  sumCharge pc u v k + roundCharge h (partialSum u v k)

variable {s z : State} {P : Program} {u v : ℤ} {k h i j : ℕ}

theorem test_charge (s : State) :
    (testState 26 (s.pc+3) s).time =
      s.time + (6 + addressBits (s.pc+3) + bits (s.mem 26)) := rfl

theorem transfer_charge (s : State) (target : ℕ) :
    (transfer ctl target s).time = s.time + (22 + addressBits target) := by
  change s.time + 11 + (10 + addressBits target + bits ((s.mem.update 256 1) 256)) = _
  simp only [Finsupp.update_apply, ite_true]
  rw [show bits (1 : ℤ) = 1 by rfl]
  omega

theorem init_charge (x : Inputs s.mem u v k h) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered (block initOps)) s.pc))
    (path : run P 6 s = PMF.pure z) : z.time = s.time + (53 + addressBits k) := by
  rw [block_charge (ops := initOps) rfl live code path]
  have sub (m : Memory) : instructionCost m (.sub 26 202 24) =
      19 + bits (m 202) + bits (m 24) := rfl
  simp [initOps, blockCharge, Named.Op.lower, Op.instruction, Op.eval,
    Finsupp.update_apply, sub, x.count]
  change (7 + (7 + (7 + (6 + (7 + (19 + addressBits k + 0)))))) = _
  omega

theorem body_charge (start : Head u v k h i j s.mem) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered (block stepOps)) s.pc))
    (path : run P 7 s = PMF.pure z) :
    z.time = s.time + bodyCharge u v k (partialSum u v i) := by
  rw [block_charge (ops := stepOps) rfl live code path]
  have inc (m : Memory) : instructionCost m (.add 24 24 25) =
      16 + bits (m 24) + bits (m 25) := rfl
  have fac (m : Memory) : instructionCost m (.mul 26 201 24) =
      19 + (bits (m 201) + 1) * (bits (m 24) + 1) := rfl
  have pow (m : Memory) : instructionCost m (.mul 23 23 200) =
      19 + (bits (m 23) + 1) * (bits (m 200) + 1) := rfl
  have num (m : Memory) : instructionCost m (.mul 21 21 26) =
      16 + (bits (m 21) + 1) * (bits (m 26) + 1) := rfl
  have add (m : Memory) : instructionCost m (.add 21 21 23) =
      16 + bits (m 21) + bits (m 23) := rfl
  have den (m : Memory) : instructionCost m (.mul 22 22 26) =
      16 + (bits (m 22) + 1) * (bits (m 26) + 1) := rfl
  have sub (m : Memory) : instructionCost m (.sub 26 202 24) =
      19 + bits (m 202) + bits (m 24) := rfl
  simp [stepOps, blockCharge, Named.Op.lower, Op.instruction, Op.eval,
    Finsupp.update_apply, inc, fac, pow, num, add, den, sub, start.inputs.numerator,
    start.inputs.denominator, start.inputs.count, start.one, start.fields.num, start.fields.den,
    start.fields.power, start.fields.index, bodyCharge, show bits (1 : ℤ) = 1 by rfl, Nat.add_assoc]

end CVPRelease.ExpLoop
