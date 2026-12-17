import ExactCVP.ReleaseTinyScanImage

/-! # Bounds for all operands and all words written -/

namespace CVPRelease.TinyScan

open LinftySVP.Algorithm (Memory bits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec digits solve)
open Tiny (leafCount)
open ScoreRAM (Traced)
open Edge (RowAt TableAt ExactRun Observed Log)


open LinftySVP.Algorithm (Instr deterministicState bits_add_bound bits_sub_bound bits_mul_bound)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)
open LinftySVP.WordRAM.Compiler (InstructionBounds)

variable {p : Ports} {n w L d H : ℕ} {C : Table n} {b : Vec n} {m : Memory} {op : Instr}
  {s : State}

theorem transfer_le (p : Ports) (n w L : ℕ) : transferWidth n w ≤ wordBound p n w L := by
  unfold wordBound width BackRAM.width transferWidth Backsolve.limit
  rw [Nat.succ_mul n]
  unfold Backsolve.step
  omega

/-- Products get space for both input widths and sums for the carry.
Branch conditions can be the result of an earlier write. -/
def dataBits (p : Ports) (n w L : ℕ) := 2 * wordBound p n w L + 1

def Initialized (d : ℕ) (s : State) := ∀ r ∈ needed s.pc, bits (s.mem r) ≤ 2*d+1

def Bounded (d : ℕ) (s : State) (op : Instr) : Prop :=
  (∀ z ∈ operands s.mem op, bits z ≤ 2*d+1) ∧
  ∀ x, writeTarget s.mem op = some x → bits ((deterministicState s op).mem x) ≤ 2*d+1

theorem reads (bound : InstructionBounds H d s.mem op) (ok : valid s.pc op = true)
    (live : Initialized d s) (hi : transferWidth n w ≤ d)
    (access : Allowed p w C b m (Chunks.indirect s.mem (some op))) :
    ∀ z ∈ operands s.mem op, bits z ≤ 2*d+1 := by
  have inc : d ≤ 2*d+1 := by omega
  cases op with
  | jmpPos r t =>
    simpa only [operands, List.forall_mem_singleton] using live r (test_ready ok)
  | load r a | store a r =>
    simp [operands]
    exact ⟨bound.2.2.2.trans inc, access.2.2.1.trans (hi.trans inc)⟩
  | halt | randBit => simp [operands]
  | const r v => simpa [operands] using bound.2.trans inc
  | _ =>
    simp only [InstructionBounds] at bound
    simp [operands]
    exact ⟨bound.2.2.2.1.trans inc, bound.2.2.2.2.trans inc⟩

theorem written (bound : InstructionBounds H d s.mem op) (ok : valid s.pc op = true)
    (hi : transferWidth n w ≤ d) (access : Allowed p w C b m (Chunks.indirect s.mem (some op))) :
    ∀ x, writeTarget s.mem op = some x → bits ((deterministicState s op).mem x) ≤ 2*d+1 := by
  have inc : d ≤ 2*d+1 := by omega
  have upd (r : ℕ) (v : ℤ) (h : bits v ≤ 2*d+1) :
      ∀ x, some r = some x → bits ((s.mem.update r v) x) ≤ 2*d+1 := by
    intro x eq
    obtain rfl := Option.some.inj eq
    simpa using h
  cases op with
  | const r v => exact upd r v (bound.2.trans inc)
  | add r a t => exact upd r _ ((bits_add_bound _ _ bound.2.2.2.1 bound.2.2.2.2).trans (by omega))
  | sub r a t => exact upd r _ ((bits_sub_bound _ _ bound.2.2.2.1 bound.2.2.2.2).trans (by omega))
  | mul r a t =>
    have bnd := Nat.add_le_add bound.2.2.2.1 bound.2.2.2.2
    exact upd r _ ((bits_mul_bound _ _).trans (bnd.trans (by omega)))
  | ediv r a t =>
    have h : bits (s.mem a / s.mem t) ≤ bits (s.mem a) :=
      Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..)
    exact upd r _ (h.trans (bound.2.2.2.1.trans inc))
  | emod r a t =>
    apply upd r (s.mem a % s.mem t)
    by_cases hz : s.mem t = 0
    · rw [hz, Int.emod_zero]
      exact bound.2.2.2.1.trans inc
    have := Int.emod_nonneg (s.mem a) hz
    have := Int.emod_lt (s.mem a) hz
    have le : (s.mem a % s.mem t).natAbs ≤ (s.mem t).natAbs := by omega
    exact (Nat.size_le_size le).trans (bound.2.2.2.2.trans inc)
  | load r a => exact upd r _ (access.2.2.1.trans (hi.trans inc))
  | store a r => exact upd (s.mem a).toNat _ (access.2.2.1.trans (hi.trans inc))
  | jmpPos => intro x no; cases no
  | halt | randBit => cases ok

theorem Initialized.next (live : Initialized d s) (ok : valid s.pc op = true)
    (bnd : Bounded d s op) : Initialized d (deterministicState s op) := by
  intro x hx
  by_cases change : writeTarget s.mem op = some x
  · exact bnd.2 x change
  have old := (next_ready ok hx).resolve_right change
  have eq : (deterministicState s op).mem x = s.mem x := by
    cases op <;> simp only [writeTarget, Option.some.injEq] at change <;>
      first | rfl | simp [deterministicState, FasterSVP.RAM.State.advance, FasterSVP.RAM.Instr.exec,
        Finsupp.update_apply, Ne.symm change]
  rw [eq]
  exact live _ old

#print axioms reads
#print axioms written
#print axioms Initialized.next

end CVPRelease.TinyScan
