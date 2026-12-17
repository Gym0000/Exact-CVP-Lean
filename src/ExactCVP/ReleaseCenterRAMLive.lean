import ExactCVP.ReleaseCenterRAMTrace

/-!
# Product liveness

A multiplication can in principle produce twice the operand width.
Here every such result is consumed on all returning paths. The local
instruction offsets below specify a register needed on entry at that PC.
Zero means no requirement. The check uses the actual unpadded image
and checks both edges of every branch, including the first loop exit.
-/

namespace CVPRelease.CenterRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open CVPBase.Distance (clear)
open LinftySVP.Algorithm (init step_deterministic deterministicState run_add run_halted)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open GaussRAM (relocate Aligned PriceTrace)

/-- Product denominator, cleared coefficient or signed term awaiting use. -/
def watch (pc : ℕ) : ℕ :=
  if (6 ≤ pc ∧ pc ≤ 26) ∨ (37 ≤ pc ∧ pc ≤ 39) then 21
  else if 30 ≤ pc ∧ pc ≤ 33 ∨ pc = 42 then 26
  else if pc = 34 then 27 else 0

def consumed (r : ℕ) : Instr → Bool
  | .sub _ a b => decide (r = a ∨ r = b)
  | op => uses r op

def passes (r : ℕ) : Instr → Bool
  | .const a _ | .add a _ _ | .sub a _ _ | .mul a _ _ | .load a _
  | .ediv a _ _ | .emod a _ _ => decide (r ≠ a)
  | .jmpPos _ t => decide (r = watch t)
  | _ => false

def productDest (pc : ℕ) : Instr → Bool
  | .mul r _ _ => decide (r ≠ 0 ∧ r = watch (pc+1))
  | _ => true

def flow (pc : ℕ) (op : Instr) : Bool :=
  let r := watch pc
  productDest pc op && (decide (r = 0) || consumed r op ||
    (decide (r = watch (pc+1)) && passes r op))

def flowChecks : ℕ → Program → Bool
  | _, [] => true
  | pc, op :: tail => flow pc op && flowChecks (pc+1) tail

theorem flow_checked : flowChecks 0 (image text) = true := rfl

variable {base pc r k cells d : ℕ} {i : Instr} {P : Program} {s z : State}
  {states : ℕ → State} {ops : ℕ → Instr} {m : Memory}

private theorem flow_get (ok : flowChecks base P = true) (fetch : P[pc]? = some i) :
    flow (base+pc) i = true := by
  induction P generalizing base pc with
  | nil => simp at fetch
  | cons op tail ih =>
    rw [flowChecks, Bool.and_eq_true] at ok
    cases pc with
    | zero =>
      obtain rfl : op = i := Option.some.inj fetch
      exact ok.1
    | succ pc =>
      rw [show base + pc.succ = base + 1 + pc by omega]
      exact ih ok.2 (pc := pc) fetch

private theorem consumed_bits (h : consumed r i = true)
    (bound : InstructionBounds cells d m (relocate base i)) : bits (m r) ≤ d := by
  have ok : uses r i = true ∨ ∃ a l b, i = .sub a l b ∧ (r = l ∨ r = b) := by
    cases i <;> first | exact .inl h | simp_all [consumed]
  rcases ok with ok | ⟨_, _, _, rfl, rfl | rfl⟩
  · exact uses_bits (uses_shift base ok) bound
  · exact bound.2.2.2.1
  · exact bound.2.2.2.2

private theorem pass_step (h : passes r i = true) (atPc : s.pc = base+pc)
    (next : r = watch (pc+1)) :
    let u := deterministicState s (relocate base i)
    u.mem r = s.mem r ∧ r = watch (u.pc - base) := by
  have off : base + pc + 1 - base = pc + 1 := by omega
  cases i <;> simp [passes] at h
  all_goals simp [deterministicState, FasterSVP.RAM.State.advance, FasterSVP.RAM.Instr.exec,
    relocate, Finsupp.update_apply, atPc, off, ← next, h]
  split <;> simp [off, ← next, h]

/-- The local PC and original instruction for any executed step. -/
theorem source_step (code : At P s.pc (fragment ctl (lowered text) s.pc))
    (tr : PriceTrace P s z k states ops) (data : LocalPrefix P s.pc 76 s k cells d)
    (j : ℕ) (hj : j < k) :
    let pc := (states j).pc - s.pc
    (states j).pc = s.pc + pc ∧
    ∃ op, ops j = relocate s.pc op ∧ flow pc op = true ∧
      InstructionBounds cells d (states j).mem (ops j) := by
  intro pc
  obtain ⟨live, low, high, _⟩ := data j hj _ (tr.support hj.le)
  have eq : (states j).pc = s.pc + pc := by unfold pc; omega
  have lim : pc < (image text).length := by
    rw [image, LinftySVP.Algorithm.Structured.fragment_length, text_size]
    unfold pc
    omega
  have fetch := tr.fetch j hj
  have bound := data.bounds j hj _ (tr.support hj.le) live _ fetch
  rw [image_at] at code
  have get := code pc (by simpa using lim)
  rw [← eq, fetch, List.getElem?_map, List.getElem?_eq_getElem lim] at get
  have cert := flow_get flow_checked (List.getElem?_eq_getElem lim)
  rw [Nat.zero_add] at cert
  exact ⟨eq, _, Option.some.inj get, cert, bound⟩

theorem watched_size (code : At P s.pc (fragment ctl (lowered text) s.pc))
    (tr : PriceTrace P s z k states ops) (data : LocalPrefix P s.pc 76 s k cells d)
    (exitPc : z.pc = s.pc + 76) (j : ℕ) (hj : j ≤ k) :
    ∀ r, r ≠ 0 → r = watch ((states j).pc - s.pc) → bits ((states j).mem r) ≤ d := by
  induction hj using Nat.decreasingInduction with
  | self =>
    intro r ne eq
    rw [tr.finish, exitPc, Nat.add_sub_cancel_left] at eq
    exact (ne eq).elim
  | of_succ j lt ih =>
    intro r ne eq
    obtain ⟨pc, op, operational, cert, bound⟩ := source_step code tr data j lt
    simp only [flow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ← eq, ne,
      false_or] at cert
    rw [operational] at bound
    rcases cert.2 with read | ⟨next, pass⟩
    · exact consumed_bits read bound
    · have step := tr.next j lt
      rw [operational] at step
      have result := pass_step pass pc next
      rw [← step] at result
      rw [← result.1]
      exact ih r ne result.2

theorem product_size (code : At P s.pc (fragment ctl (lowered text) s.pc))
    (tr : PriceTrace P s z k states ops) (data : LocalPrefix P s.pc 76 s k cells d)
    (exitPc : z.pc = s.pc + 76) (j : ℕ) (hj : j < k)
    (r a b : ℕ) (mul : ops j = .mul r a b) :
    bits ((states j).mem a * (states j).mem b) ≤ d := by
  obtain ⟨pc, op, operational, cert, _⟩ := source_step code tr data j hj
  have eq : op = .mul r a b := by
    have e := operational.symm.trans mul
    cases op <;> first | exact e | cases e
  subst op
  have dest := (Bool.and_eq_true_iff.mp cert).1
  rw [productDest, decide_eq_true_eq] at dest
  have next := tr.next j hj
  rw [mul] at next
  have pos : (states (j+1)).pc = (states j).pc + 1 := by rw [next]; rfl
  have wd := watched_size code tr data exitPc (j+1) hj r dest.1 (by
    rw [pos, show (states j).pc+1-s.pc = (states j).pc-s.pc+1 by omega]
    exact dest.2)
  rw [next] at wd
  change bits (((states j).mem.update r ((states j).mem a * (states j).mem b)) r) ≤ d at wd
  simpa using wd

#print axioms product_size

end CVPRelease.CenterRAM

