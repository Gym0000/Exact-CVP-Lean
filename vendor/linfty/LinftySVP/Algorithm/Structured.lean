module

public import LinftySVP.Algorithm.Model

@[expose] public section


/-!
# Structured programs for the charged integer RAM

This is an additive front end for `Algorithm.Model`.  Its leaves are a closed
instruction algebra; no leaf accepts a Lean function or an arbitrary PMF.
`Stmt.whilePos` is a run-time loop in one fixed finite program.  Static calls
are expressed by inserting the callee's `Stmt` into `Stmt.seq`.

The independent interpreter below evaluates primitive effects itself and uses
the existing fair coin.  Its small steps include the administrative control
steps of the structured language.  In particular, an unconditional transfer is
a charged write of one followed by a charged positive test.  `compile_correct`
identifies the entire PMF, including memory and resource counters, for every
fuel, rather than merely identifying the set of possible answers.

The reserved control cell is real live memory.  `compileWith` permits an
explicit layout; `compile` chooses a fresh direct register automatically.
Indirect stores must respect this cell when a client wants the usual
high-level interpretation.  The frame rule states this as an actual dynamic
write exclusion, without asking clients to prove any code-offset property.
This initial interface provides static inlining, not a general linker for
already-halting standalone RAM programs.
-/

noncomputable section

namespace LinftySVP.Algorithm.Structured

/-- The closed executable leaf algebra. Addresses are direct integer cells;
indirect pointers retain the backend's `Int.toNat` convention. -/
inductive Op where
  | const (dst : ℕ) (value : ℤ)
  | add (dst left right : ℕ)
  | sub (dst left right : ℕ)
  | mul (dst left right : ℕ)
  | ediv (dst left right : ℕ)
  | emod (dst left right : ℕ)
  | load (dst pointer : ℕ)
  | store (pointer source : ℕ)
  | fairBit (dst : ℕ)
  deriving DecidableEq

def Op.instruction : Op → Instr
  | .const d z => .const d z
  | .add d a b => .add d a b
  | .sub d a b => .sub d a b
  | .mul d a b => .mul d a b
  | .ediv d a b => .ediv d a b
  | .emod d a b => .emod d a b
  | .load d a => .load d a
  | .store a b => .store a b
  | .fairBit d => .randBit d

/-- Source primitive semantics, defined without `Instr.exec` or RAM `step`.
The Boolean is used only by the fair-bit constructor. -/
def Op.eval (m : Memory) (bit : Bool) : Op → Memory
  | .const d z => m.update d z
  | .add d a b => m.update d (m a + m b)
  | .sub d a b => m.update d (m a - m b)
  | .mul d a b => m.update d (m a * m b)
  | .ediv d a b => m.update d (m a / m b)
  | .emod d a b => m.update d (m a % m b)
  | .load d a => m.update d (m (m a).toNat)
  | .store a b => m.update (m a).toNat (m b)
  | .fairBit d => m.update d (if bit then 1 else 0)

def Op.writeAddress (m : Memory) : Op → ℕ
  | .const d _ | .add d _ _ | .sub d _ _ | .mul d _ _
  | .ediv d _ _ | .emod d _ _ | .load d _ | .fairBit d => d
  | .store a _ => (m a).toNat

def Op.registers : Op → Finset ℕ
  | .const d _ | .fairBit d => {d}
  | .add d a b | .sub d a b | .mul d a b | .ediv d a b | .emod d a b => {d, a, b}
  | .load d a | .store d a => {d, a}

theorem Op.eval_preserves (op : Op) (m : Memory) (bit : Bool) (a : ℕ)
    (h : a ≠ op.writeAddress m) : op.eval m bit a = m a := by
  cases op <;> simp_all [Op.eval, Op.writeAddress, Finsupp.update_apply]

/-- No source leaf can halt or jump; only the structured constructors create
control transfers. A loop's test reads the cell anew on every iteration. -/
inductive Stmt where
  | skip
  | atom (op : Op)
  | seq (first second : Stmt)
  | ifPos (condition : ℕ) (yes no : Stmt)
  | whilePos (condition : ℕ) (body : Stmt)
  deriving DecidableEq

def Stmt.registers : Stmt → Finset ℕ
  | .skip => ∅
  | .atom op => op.registers
  | .seq a b => a.registers ∪ b.registers
  | .ifPos r a b => insert r (a.registers ∪ b.registers)
  | .whilePos r a => insert r a.registers

/-- Source control events. This is also the set of program locations used by
the independent small-step interpreter; it contains no machine instruction. -/
inductive Event where
  | op (operation : Op)
  | test (condition target : ℕ)
  | stop
  deriving DecidableEq

def Event.instruction : Event → Instr
  | .op operation => operation.instruction
  | .test a t => .jmpPos a t
  | .stop => .halt

def Event.cost (e : Event) (m : Memory) : ℕ := instructionCost m e.instruction

/-- Administrative source locations are fixed from the source text. In an
`if`, the false block falls through to a two-step transfer past the true block.
In a `while`, exit and back-edge transfers each have two charged steps. -/
def locations (control : ℕ) : Stmt → ℕ → List Event
  | .skip, _ => []
  | .atom op, _ => [.op op]
  | .seq a b, base =>
      let first := locations control a base
      first ++ locations control b (base + first.length)
  | .ifPos r yes no, base =>
      let negative := locations control no (base + 1)
      let positive := locations control yes (base + negative.length + 3)
      [.test r (base + negative.length + 3)] ++ negative ++
        [.op (.const control 1),
          .test control (base + negative.length + 3 + positive.length)] ++ positive
  | .whilePos r body, base =>
      let code := locations control body (base + 3)
      [.test r (base + 3), .op (.const control 1),
        .test control (base + code.length + 5)] ++ code ++
        [.op (.const control 1), .test control base]

/-- Text size depends only on the fixed source, not on input or loop count. -/
def Stmt.size : Stmt → ℕ
  | .skip => 0
  | .atom _ => 1
  | .seq a b => a.size + b.size
  | .ifPos _ yes no => yes.size + no.size + 3
  | .whilePos _ body => body.size + 5

@[simp] theorem locations_length (control : ℕ) (c : Stmt) (base : ℕ) :
    (locations control c base).length = c.size := by
  induction c generalizing base with
  | skip => rfl
  | atom => rfl
  | seq a b ha hb => simp [locations, Stmt.size, ha, hb]
  | ifPos r yes no hy hn => simp [locations, Stmt.size, hy, hn]; omega
  | whilePos r body hb => simp [locations, Stmt.size, hb]

def sourceCode (control : ℕ) (c : Stmt) : List Event :=
  locations control c 0 ++ [.stop]

def compileWith (control : ℕ) (c : Stmt) : Program :=
  (sourceCode control c).map Event.instruction

/-- Explicit source effects, with an independent fair bit for each encounter
of `Op.fairBit`. Counters are the backend's ghost metadata, never source data. -/
def eventStep (e : Event) (s : State) : PMF State :=
  match e with
  | .stop => PMF.pure (s.advance (e.cost s.mem) s.pc s.mem true)
  | .test a target =>
      PMF.pure (s.advance (e.cost s.mem)
        (if 0 < s.mem a then target else s.pc + 1) s.mem false)
  | .op (.fairBit d) =>
      coin.map fun b => s.advance (e.cost s.mem) (s.pc + 1)
        (Op.eval s.mem b (.fairBit d)) false
  | .op op =>
      PMF.pure (s.advance (e.cost s.mem) (s.pc + 1) (op.eval s.mem false) false)

theorem eventStep_eq (e : Event) (s : State) (P : Program)
    (hs : s.halted = false) (hp : P[s.pc]? = some e.instruction) :
    step P s = eventStep e s := by
  cases e with
  | stop => simp [step, FasterSVP.RAM.step, hs, hp, eventStep, Event.cost,
      Event.instruction]
  | test a t => simp [step, FasterSVP.RAM.step, hs, hp, eventStep, Event.cost,
      Event.instruction, FasterSVP.RAM.Instr.exec]
  | op op =>
      cases op <;>
        simp_all [step, FasterSVP.RAM.step, eventStep, Event.cost, Event.instruction,
          Op.instruction, Op.eval, FasterSVP.RAM.Instr.exec]

/-! ## Placement and static call composition

`At` and the branch layout follow the already checked local
`Search.PrefixTableCost.TableRAM.Code` design. They are repeated here at the
common layer so that this module never imports a search implementation.
-/

/-- A returning fragment has no final halt. All internal targets are resolved
at the final placement address by the shared front end. -/
def fragment (control : ℕ) (c : Stmt) (entry : ℕ) : Program :=
  (locations control c entry).map Event.instruction

@[simp] theorem fragment_length (control : ℕ) (c : Stmt) (entry : ℕ) :
    (fragment control c entry).length = c.size := by simp [fragment]

theorem compileWith_eq_fragment (control : ℕ) (c : Stmt) :
    compileWith control c = fragment control c 0 ++ [.halt] := by
  simp [compileWith, fragment, sourceCode, Event.instruction]

@[simp] theorem fragment_seq (control : ℕ) (a b : Stmt) (entry : ℕ) :
    fragment control (.seq a b) entry =
      fragment control a entry ++ fragment control b (entry + a.size) := by
  simp [fragment, locations]

/-- Text placement in any caller code image. The two projection lemmas are
the reusable proof that concatenated fragments have the right entry address. -/
def At (P : Program) (entry : ℕ) (text : Program) : Prop :=
  ∀ j < text.length, P[entry + j]? = text[j]?

theorem At.left {P a b : Program} {entry : ℕ} (h : At P entry (a ++ b)) : At P entry a := by
  intro j hj
  simpa only [List.getElem?_append_left hj] using h j (by simp; omega)

theorem At.right {P a b : Program} {entry : ℕ} (h : At P entry (a ++ b)) :
    At P (entry + a.length) b := by
  intro j hj
  have he := h (a.length + j) (by simp; omega)
  rw [List.getElem?_append_right (by omega)] at he
  simpa [Nat.add_assoc] using he

theorem At.self (P : Program) : At P 0 P := by intro j _; simp

theorem At.first {P : Program} {control entry : ℕ} {a b : Stmt}
    (h : At P entry (fragment control (.seq a b) entry)) :
    At P entry (fragment control a entry) := by
  rw [fragment_seq] at h
  exact h.left

theorem At.second {P : Program} {control entry : ℕ} {a b : Stmt}
    (h : At P entry (fragment control (.seq a b) entry)) :
    At P (entry + a.size) (fragment control b (entry + a.size)) := by
  rw [fragment_seq] at h
  simpa using h.right

/-- A primitive call is valid in arbitrary caller memory and caller code.
For fair bits this is an equality of PMFs, not merely a support statement. -/
theorem run_atom (P : Program) (control : ℕ) (op : Op) (s : State)
    (hs : s.halted = false) (hcode : At P s.pc (fragment control (.atom op) s.pc)) :
    run P 1 s = eventStep (.op op) s := by
  rw [run_one]
  apply eventStep_eq _ _ _ hs
  simpa [fragment, locations, Event.instruction] using hcode 0 (by simp [fragment, locations])

/-- A deterministic returning-fragment certificate. The result function is a
specification observation, and the mandatory `correct` field proves its whole
costed execution. There is no operation for evaluating that function for free.
Fair programs use `compile_correct`/`run_atom` and PMF bind instead. -/
structure Deterministic (control : ℕ) (c : Stmt) where
  result : State → State
  steps : State → ℕ
  result_pc : ∀ s, (result s).pc = s.pc + c.size
  result_running : ∀ s, s.halted = false → (result s).halted = false
  correct : ∀ P s, s.halted = false → At P s.pc (fragment control c s.pc) →
    run P (steps s) s = PMF.pure (result s)


/-- All deterministic closed primitives have a shared returning-call proof. -/
def Deterministic.atom (control : ℕ) (op : Op)
    (hfair : ∀ d, op ≠ .fairBit d) : Deterministic control (.atom op) where
  result s := s.advance (instructionCost s.mem op.instruction) (s.pc + 1)
    (op.eval s.mem false) false
  steps _ := 1
  result_pc _ := rfl
  result_running _ _ := rfl
  correct P s hs hcode := by
    rw [run_atom P control op s hs hcode]
    cases op <;> simp [eventStep, Event.cost, Event.instruction]
    exact (hfair _ rfl).elim

/-- The shared two-instruction implementation of an unconditional transfer.
It writes one to a real control cell, and both instruction costs are retained. -/
def transfer (control target : ℕ) (s : State) : State :=
  deterministicState (constState s control 1) (.jmpPos control target)

@[simp] theorem transfer_pc (control target : ℕ) (s : State) :
    (transfer control target s).pc = target := by
  simp [transfer, deterministicState, constState, FasterSVP.RAM.Instr.exec,
    FasterSVP.RAM.State.advance]

@[simp] theorem transfer_mem (control target : ℕ) (s : State) :
    (transfer control target s).mem = s.mem.update control 1 := rfl

theorem run_transfer (P : Program) (control target : ℕ) (s : State)
    (hs : s.halted = false)
    (hcode : At P s.pc [.const control 1, .jmpPos control target]) :
    run P 2 s = PMF.pure (transfer control target s) := by
  have hj : P[(constState s control 1).pc]? = some (.jmpPos control target) := by
    simpa [constState, FasterSVP.RAM.State.advance] using hcode 1 (by simp)
  change (step P s).bind (run P 1) = _
  rw [step_const P s control 1 hs (by simpa using hcode 0 (by simp)), PMF.pure_bind, run_one]
  exact step_deterministic P _ _ rfl hj (by intro h; cases h) (by intro a h; cases h)

def testState (condition target : ℕ) (s : State) : State :=
  deterministicState s (.jmpPos condition target)

theorem testState_pc (condition target : ℕ) (s : State) :
    (testState condition target s).pc = if 0 < s.mem condition then target else s.pc + 1 := rfl

@[simp] theorem fragment_ifPos (control condition : ℕ) (yes no : Stmt) (entry : ℕ) :
    fragment control (.ifPos condition yes no) entry =
      [.jmpPos condition (entry + no.size + 3)] ++ fragment control no (entry + 1) ++
        [.const control 1, .jmpPos control (entry + no.size + 3 + yes.size)] ++
          fragment control yes (entry + no.size + 3) := by
  simp [fragment, locations, Event.instruction, Op.instruction]

@[simp] theorem fragment_whilePos (control condition : ℕ) (body : Stmt) (entry : ℕ) :
    fragment control (.whilePos condition body) entry =
      [.jmpPos condition (entry + 3), .const control 1,
        .jmpPos control (entry + body.size + 5)] ++ fragment control body (entry + 3) ++
          [.const control 1, .jmpPos control entry] := by
  simp [fragment, locations, Event.instruction, Op.instruction]

/-- All placement obligations for a run-time loop, proved once centrally. -/
theorem At.whileParts {P : Program} {control condition entry : ℕ} {body : Stmt}
    (hcode : At P entry (fragment control (.whilePos condition body) entry)) :
    P[entry]? = some (.jmpPos condition (entry + 3)) ∧
    At P (entry + 1) [.const control 1, .jmpPos control (entry + body.size + 5)] ∧
    At P (entry + 3) (fragment control body (entry + 3)) ∧
    At P (entry + 3 + body.size) [.const control 1, .jmpPos control entry] := by
  have hp : At P entry
      (([.jmpPos condition (entry + 3)] ++
        [.const control 1, .jmpPos control (entry + body.size + 5)]) ++
          (fragment control body (entry + 3) ++ [.const control 1, .jmpPos control entry])) := by
    simpa only [fragment_whilePos, List.append_assoc, List.cons_append, List.nil_append] using hcode
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hp.left.left 0 (by simp)
  · simpa using hp.left.right
  · simpa using hp.right.left
  · simpa using hp.right.right

theorem compileWith_halt (control : ℕ) (c : Stmt) :
    (compileWith control c)[c.size]? = some .halt := by
  rw [compileWith_eq_fragment, List.getElem?_append_right (by simp)]
  simp

end LinftySVP.Algorithm.Structured
