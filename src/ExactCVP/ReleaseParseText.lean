import ExactCVP.ReleaseParseFrame

/-!
# Fixed text on the public RAM

The loop edges are the absolute jumps of IntegerStream. Its entry block
and its only indirect write are fixed structured texts, placed inside the
same 46 instructions. In particular no control transfer borrows cell 256.
-/

namespace CVPRelease.Parse

open LinftySVP.Algorithm (Program State Memory bits)
open LinftySVP.Algorithm.Structured (At fragment SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose
open CVPBase.IntegerStream (Stable)
open Pilot.Relay (lower oldClean)

/-- The old machine's resolved returning image, with no external data in its text. -/
def code (e : ℕ) : Program := Input.raiseProgram (CVPBase.IntegerStream.code e)

@[simp] theorem code_length (e : ℕ) : (code e).length = 46 := by simp [code]

theorem code_clean (e : ℕ) : (code e).all oldClean = true := rfl

/-- The real entry adds the source length to its address and sets up the writer. -/
def initOps : Ops :=
  [.add ⟨6, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩,
   .const ⟨7, by decide⟩ 30, .const ⟨8, by decide⟩ 1]

def initText : Text := block initOps

/-- Each complete record runs this same store and increment, at offset 38. -/
def commitOps : Ops :=
  [.store ⟨7, by decide⟩ ⟨0, by decide⟩,
   .add ⟨7, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩]

def commitText : Text := block commitOps

theorem init_clean : RSA.Machine.Primitives.coinFree (lowered initText) = true := rfl
theorem commit_clean : RSA.Machine.Primitives.coinFree (lowered commitText) = true := rfl

@[simp] theorem init_size : (lowered initText).size = 3 := rfl
@[simp] theorem commit_size : (lowered commitText).size = 2 := rfl

/-- Only the first n destinations are writable. We will take n to be
the actual number of complete fields, possibly zero. -/
def writes (n : ℕ) : Finset ℕ := Finset.range 12 ∪ Finset.Ico 30 (30 + n)

@[simp] theorem mem_writes {i n : ℕ} : i ∈ writes n ↔ i < 12 ∨ 30 ≤ i ∧ i < 30 + n := by
  simp [writes]

theorem writes_mono {n l : ℕ} (h : n ≤ l) : writes n ⊆ writes l := by
  intro i hi
  rw [mem_writes] at *
  omega

/-- This is a pricing window. No packet or allocated heap is required. -/
def window (F L : ℕ) : Window := ⟨258, F, L, by decide⟩

variable {P : Program} {e a n d F L : ℕ} {s t : State} {m : Memory}
  {w : Window} {E : Finset ℕ} {ops : Ops} {z : ℤ}

theorem placed (h : At P e (code e)) :
    CVPMachine.Algorithm.Structured.At (lower P) e (CVPBase.IntegerStream.code e) := by
  simpa only [code, Input.lower_raiseProgram] using Input.lower_placement h

theorem init_at (h : At P e (code e)) :
    At P e (fragment ctl (lowered initText) e) := by
  intro i hi
  change i < 3 at hi
  refine (h i (by rw [code_length]; omega)).trans ?_
  interval_cases i <;> rfl

theorem commit_at (h : At P e (code e)) :
    At P (e + 38) (fragment ctl (lowered commitText) (e + 38)) := by
  intro i hi
  change i < 2 at hi
  rw [Nat.add_assoc]
  refine (h (38 + i) (by rw [code_length]; omega)).trans ?_
  interval_cases i <;> rfl

/-- The exact time in instructions, deterministic memory, frame, and
placement-independent write restriction for a straight-line text. -/
structure Block (w : Window) (ops : Ops) (m : Memory) (E : Finset ℕ) : Prop where
  steps : Steps w (block ops) m (evalBlock ops m) ops.length
  frame : SameOutside E m (evalBlock ops m)
  pre : PrefixIn (block ops) m ops.length E

theorem block_proof (safe : safeBlock w ops m) (dest : writesIn E ops m) :
    Block w ops m E :=
  ⟨Steps.block ops safe, evalBlock_frame dest, prefixIn_block ops safe dest⟩

theorem Block.runs (b : Block w ops m E) :
    Runs w (block ops) m ops.length E (fun u => u = evalBlock ops m) :=
  ⟨_, _, b.steps, le_rfl, rfl, b.frame, b.pre⟩

/-- A block observed at its actual entry state, ending at the same clocked
state for which the value and write guarantees are asserted. -/
structure Visit (w : Window) (ops : Ops) (E : Finset ℕ) (P : Program) (s t : State) : Prop where
  runs : Runs w (block ops) s.mem ops.length E (fun u => u = t.mem)
  pre : PrefixIn (block ops) s.mem ops.length E
  frame : SameOutside E s.mem t.mem
  span : Span w (s.pc + (lowered (block ops)).size) P s t ops.length
  writes : WritePrefix P s ops.length E
  pc : t.pc = s.pc + (lowered (block ops)).size
  live : t.halted = false
  mem : t.mem = evalBlock ops s.mem

theorem Block.visit (b : Block w ops s.mem E) (live : s.halted = false)
    (place : At P s.pc (fragment ctl (lowered (block ops)) s.pc)) :
    ∃ t, Visit w ops E P s t := by
  obtain ⟨t, mem, pc, halt, law⟩ := b.steps s rfl
  exact ⟨t, b.runs.result (fun _ _ eq => eq.trans mem.symm), b.pre, mem.symm ▸ b.frame,
    law P live place _ le_rfl, b.pre P s rfl live place, pc, halt live, mem⟩

theorem init_block (ptr : m 1 = ↑a) (len : m 0 = ↑L) (lo : 30 ≤ a) (cap : a + L ≤ F) :
    Block (window F L) initOps m (Finset.Ico 6 9) := by
  let w := window F L
  have room : a + L ≤ w.hi := cap
  have A := address_word (w := w) (i := a) (by omega)
  have B := address_word (w := w) (i := L) (by omega)
  have C : bits 30 ≤ (w.env 0).width := address_word (i := 30) (by omega)
  have D : bits 1 ≤ (w.env 0).width := address_word (i := 1) (by omega)
  apply block_proof
  · change safeBlock w initOps m
    simp [initOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.instruction, memoryAddresses, operands, ptr, len]
    (repeat' apply And.intro) <;> first | assumption | omega
  · simp [initOps, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.writeAddress]

theorem init_values (ptr : m 1 = ↑a) (len : m 0 = ↑L) :
    Stable (a + L) 30 (evalBlock initOps m) ∧ evalBlock initOps m 1 = ↑a := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  all_goals
    simp [initOps, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, ptr, len]

theorem init_runs (ptr : m 1 = ↑a) (len : m 0 = ↑L) (lo : 30 ≤ a) (cap : a + L ≤ F) :
    Runs (window F L) initText m 3 (Finset.Ico 6 9)
      (fun u => Stable (a + L) 30 u ∧ u 1 = ↑a) :=
  (init_block ptr len lo cap).runs.result fun _ _ eq => eq.symm ▸ init_values ptr len

/-- The old value at d is never an operand, even when the store erases it. -/
theorem commit_block (out : m 7 = ↑d) (one : m 8 = 1) (val : m 0 = z)
    (lo : 30 ≤ d) (hi : d < F) (small : bits z ≤ L) :
    Block (window F L) commitOps m {7, d} := by
  let w := window F L
  have room : d < w.hi := hi
  have A := address_word (w := w) room.le
  have B := data_word (w := w) (z := z) small
  have C : bits 1 ≤ (w.env 0).width := address_word (i := 1) (by omega)
  apply block_proof
  · change safeBlock w commitOps m
    simp [commitOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, out, val, one,
      show 7 ≠ d by omega, show 8 ≠ d by omega]
    (repeat' apply And.intro) <;> first | assumption | omega
  · simp [commitOps, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.writeAddress, out]

theorem commit_values (out : m 7 = ↑d) (one : m 8 = 1) (val : m 0 = z) (lo : 30 ≤ d) :
    evalBlock commitOps m d = z ∧ evalBlock commitOps m 7 = ↑(d + 1) := by
  simp [commitOps, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower,
    LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, out, one,
    val, show d ≠ 7 by omega, show 7 ≠ d by omega, show 8 ≠ d by omega]

theorem commit_runs (out : m 7 = ↑d) (one : m 8 = 1) (val : m 0 = z)
    (lo : 30 ≤ d) (hi : d < F) (small : bits z ≤ L) :
    Runs (window F L) commitText m 2 {7, d} (fun u => u d = z ∧ u 7 = ↑(d + 1)) :=
  (commit_block out one val lo hi small).runs.result fun _ _ eq =>
    eq.symm ▸ commit_values out one val lo

end CVPRelease.Parse

#print axioms CVPRelease.Parse.code
#print axioms CVPRelease.Parse.initText
#print axioms CVPRelease.Parse.commitText
#print axioms CVPRelease.Parse.init_runs
#print axioms CVPRelease.Parse.commit_runs
#print axioms CVPRelease.Parse.Block.visit
