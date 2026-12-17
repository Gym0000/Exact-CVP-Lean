import ExactCVP.ReleaseReverseRAMBudget

/-!
# Charges of individual operations

The clock sum also gives an operand bound on every actual fetch,
including the tested value of a conditional jump. This complements
the tighter instruction and changed-word bounds.
-/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)

private theorem operand_cost (m : Memory) (i : Instr) (x : ℤ) (hx : x ∈ operands m i) :
    bits x ≤ instructionCost m i := by
  cases i <;> simp [operands] at hx
  all_goals simp only [instructionCost, FasterSVP.RAM.Instr.cost, bits, Nat.mul_add,
    Nat.add_mul, Nat.one_mul, Nat.mul_one]
  all_goals first | (subst x; omega) | (rcases hx with rfl | rfl <;> omega)

variable {d r D k w p H Y fuel : ℕ} {a : Bases} {x : Problem d r D k w p}
  {P : Program} {s z v : State} {j : ℕ} {op : Instr}

/-- Price comparison for the instruction actually fetched at any
prefix in the host. Only the base addresses and entry PC enter the
placement parameter. -/
theorem Execution.fetch_budget
    (e : Execution (window a (15*d+r) k w p H Y) (s.pc+383) P s z x a H Y fuel)
    (hp : 1 ≤ p) (hj : j < fuel) (hv : v ∈ (run P j s).support) (fetch : P[v.pc]? = some op) :
    let T := timeBudget (baseBits a s.pc) (15*d+r) w p H Y
    instructionCost v.mem op ≤ T ∧ ∀ y ∈ operands v.mem op, bits y ≤ T := by
  intro T
  obtain ⟨states, ops, tr, cost⟩ := e.cost
  rw [tr.path j hj.le] at hv
  obtain rfl : v = states j := (PMF.mem_support_pure_iff _ _).mp hv
  obtain rfl : op = ops j := Option.some.inj (fetch.symm.trans (tr.fetch j hj))
  have cap := (e.budget hp).2.1
  rw [cost] at cap
  have one : instructionCost (states j).mem (ops j) ≤ T :=
    (Finset.single_le_sum (f := fun l => instructionCost (states l).mem (ops l))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)).trans (Nat.le_of_add_le_add_left cap)
  exact ⟨one, fun y hy => (operand_cost _ _ y hy).trans one⟩

#print axioms Execution.fetch_budget

end CVPRelease.ReverseRAM
