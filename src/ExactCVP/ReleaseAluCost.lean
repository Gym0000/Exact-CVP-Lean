import ExactCVP.ReleaseStep
import ExactCVP.ReleaseAddress

/-!
# Arithmetic effects and charges of the fixed compiler

The guest and the physical operation pay the same operand-dependent term.
The two fetches and the store pay only for individual word lengths. The
bounds below include the new journal entry and the last padding instruction.
-/

namespace CVPRelease.Alu

open LinftySVP.Algorithm CVPRelease.Guest CVPRelease.Simulation

/-- The five arithmetic constructors of the raw machine. -/
inductive Kind where
  | add | sub | mul | ediv | emod

namespace Kind

def instr : Kind → ℕ → ℕ → ℕ → Instr
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .ediv => .ediv
  | .emod => .emod

/-- Euclidean division and remainder have the machine's total integer semantics. -/
def eval : Kind → ℤ → ℤ → ℤ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .ediv => (· / ·)
  | .emod => (· % ·)

/-- The part of the charge shared by the guest and physical opcodes. -/
def work (op : Kind) (x y : ℤ) : ℕ :=
  match op with
  | .add | .sub => bits x + bits y
  | .mul | .ediv | .emod => (bits x + 1) * (bits y + 1)

theorem work_ge (op : Kind) (x y : ℤ) : bits x + bits y ≤ op.work x y := by
  cases op <;> simp only [work, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] <;> omega

theorem result_bits (op : Kind) (x y : ℤ) : bits (op.eval x y) ≤ bits x + bits y + 1 := by
  cases op with
  | add => exact bits_add_bound x y (Nat.le_add_right ..) (Nat.le_add_left ..)
  | sub => exact bits_sub_bound x y (Nat.le_add_right ..) (Nat.le_add_left ..)
  | mul => exact (bits_mul_bound x y).trans (Nat.le_succ _)
  | ediv =>
    have div : bits (x / y) ≤ bits x := Nat.size_le_size (Int.natAbs_ediv_le_natAbs x y)
    exact div.trans ((Nat.le_add_right ..).trans (Nat.le_succ _))
  | emod => exact (bits_emod_bound x y).trans (Nat.le_succ _)

theorem cost (op : Kind) (m : Memory) (d a b : ℕ) :
    instructionCost m (op.instr d a b) =
      1 + addressBits d + addressBits a + addressBits b + op.work (m a) (m b) := by
  cases op <;> first | rfl | exact Nat.add_assoc _ _ _

/-- Both operands are taken from the incoming memory, including when d = a or d = b. -/
theorem spec (op : Kind) (m : Memory) (d a b : ℕ) :
    Log.StepSpec (op.instr d a b) m (m.update d (op.eval (m a) (m b))) d
      (instructionCost m (op.instr d a b)) where
  exec _ := by cases op <;> rfl
  cost := rfl
  target := by cases op <;> rfl
  active := by cases op <;> simp [instr]
  deterministic := by cases op <;> simp [instr]

theorem guest_run {G : Program} {s : State} {d a b : ℕ} (op : Kind)
    (live : s.halted = false) (fetch : G[s.pc]? = some (op.instr d a b)) :
    run G 1 s = PMF.pure (s.advance (instructionCost s.mem (op.instr d a b)) (s.pc + 1)
      (s.mem.update d (op.eval (s.mem a) (s.mem b))) false) := by
  rw [run_one]
  exact (op.spec s.mem d a b).step live fetch

/-- Exact charge through the calculation of register 223, before either store. -/
def prepareCost (op : Kind) (F d a b : ℕ) (x y : ℤ) : ℕ :=
  Address.readCost F a x + Address.readCost F b y + (25 + op.work x y) +
    Address.directCost F d

/-- All sixteen executed instructions, ending with a zero write at register 239. -/
def blockCost (op : Kind) (F n d a b : ℕ) (x y : ℤ) : ℕ :=
  op.prepareCost F d a b x y + Log.charge F n d (op.eval x y) + 9

/-- A sharper local estimate before applying the simulation's price. The multiplier
of the guest charge is independent of the relative lengths of the two operands. -/
theorem blockCost_le (op : Kind) (F : ℕ) (xs : List ℕ) (m : Memory) (d a b : ℕ) :
    op.blockCost F xs.length d a b (m a) (m b) + logBits F (xs ++ [d]) ≤
      logBits F xs + 324 + 11 * addressBits F + 6 * addressBits xs.length +
      5 * instructionCost m (op.instr d a b) := by
  rw [blockCost, prepareCost, op.cost]
  have left := Address.readCost_le F a (m a)
  have right := Address.readCost_le F b (m b)
  have dest := Address.directCost_le F d
  have store := Log.charge_le F xs.length d (op.eval (m a) (m b))
  unfold Log.budget at store
  have journal := Heap.logBits_snoc_le F xs d
  have words := op.work_ge (m a) (m b)
  have result := op.result_bits (m a) (m b)
  omega

theorem blockCost_price (op : Kind) (base n F : ℕ) (xs : List ℕ) (m : Memory) (d a b : ℕ) :
    op.blockCost F xs.length d a b (m a) (m b) + logBits F (xs ++ [d]) ≤
      logBits F xs + 64 * instructionCost m (op.instr d a b) + price F base n (xs.length + 1) := by
  have bound := op.blockCost_le F xs m d a b
  have mono := price_mono F base n (show xs.length ≤ xs.length + 1 from Nat.le_succ _)
  unfold price at mono ⊢
  omega

end Kind
end CVPRelease.Alu
