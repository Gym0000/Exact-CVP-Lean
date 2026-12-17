import ExactCVP.ReleaseControlBlock

/-!
# The compiler's physical padding

Each padding instruction writes zero to register 239 and costs nine units.
The text below is a library view of precisely the replicated instructions
in `Compile.fill`, for any residual length, including zero.
-/

namespace CVPRelease.Control

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Guest

def padOp : Named.Op (Fin 256) := .const ⟨239, by decide⟩ 0

def padOps (n : ℕ) : Ops := List.replicate n padOp

def padText (n : ℕ) : Text := block (padOps n)

theorem pad_length (n : ℕ) : (padOps n).length = n := List.length_replicate

theorem pad_succ (n : ℕ) : padOps (n + 1) = padOp :: padOps n :=
  List.replicate_succ

theorem pad_fragment (n pc : ℕ) :
    fragment ctl (lowered (padText n)) pc = List.replicate n Compile.nop := by
  induction n generalizing pc with
  | zero => rfl
  | succ n ih =>
    rw [padText, pad_succ, block]
    change fragment ctl (.seq (.atom (.const 239 0)) (lowered (padText n))) pc = _
    rw [fragment_seq, ih, List.replicate_succ]
    rfl

theorem pad_writes (n : ℕ) (m : Memory) : writesIn {239} (padOps n) m := by
  induction n generalizing m with
  | zero => trivial
  | succ n ih =>
    rw [pad_succ]
    exact ⟨Finset.mem_singleton_self 239, ih _⟩

theorem pad_eval (n : ℕ) (m : Memory) :
    evalBlock (padOps n) m = if n = 0 then m else m.update 239 0 := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [pad_succ]
    change evalBlock (padOps n) (m.update 239 0) = _
    rw [ih, Finsupp.update_idem]
    simp

theorem pad_charge (n : ℕ) (m : Memory) :
    Address.blockCharge (padOps n) m = 9 * n := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [pad_succ]
    change 9 + Address.blockCharge (padOps n) (m.update 239 0) = _
    rw [ih, Nat.mul_succ, Nat.add_comm]

/-- A window exists for every input memory. In particular, the old value
of cell 239 can be nonzero and have arbitrary bit length. -/
theorem pad_runs (n : ℕ) (m : Memory) :
    ∃ w : Window, safeBlock w (padOps n) m ∧
      Runs w (padText n) m n {239} (fun u => u = if n = 0 then m else m.update 239 0) := by
  have det : ∀ op ∈ padOps n, ∀ r, op.lower bank 0 ≠ .fairBit r := by
    intro op hop r
    obtain rfl : op = padOp := List.eq_of_mem_replicate hop
    intro eq
    cases eq
  obtain ⟨w, safe⟩ := Address.block_window (padOps n) m det
  refine ⟨w, safe, ?_⟩
  simpa only [pad_length, padText] using
    (Runs.block (post := fun u => u = if n = 0 then m else m.update 239 0)
      (padOps n) safe (pad_writes n m) (pad_eval n m))

/-- Execute all and only the specified padding in a placed raw program.
The prefix bound applies to the actual intermediate machine states. -/
theorem pad_exec {H : Program} {s : State} {n : ℕ}
    (placed : Placed H s.pc (List.replicate n Compile.nop)) (live : s.halted = false) :
    ∃ t : State, run H n s = PMF.pure t ∧ t.pc = s.pc + n ∧ t.halted = false ∧
      t.mem = (if n = 0 then s.mem else s.mem.update 239 0) ∧
      t.time = s.time + 9 * n ∧ SameOutside {239} s.mem t.mem ∧ WritePrefix H s n {239} := by
  obtain ⟨w, safe, cert⟩ := pad_runs n s.mem
  have atPC : At H s.pc (fragment ctl (lowered (padText n)) s.pc) := by
    rw [pad_fragment]
    exact placed
  have full : Runs w (padText n) s.mem (padOps n).length {239}
      (fun u => u = if n = 0 then s.mem else s.mem.update 239 0) := by
    rw [pad_length]
    exact cert
  obtain ⟨t, path, pc, lt, mt, ct, fr, pre⟩ := block_exec full safe live atPC
  rw [pad_charge] at ct
  rw [pad_length] at path pc pre
  exact ⟨t, path, pc, lt, mt, ct, fr, pre H s rfl live atPC⟩

end CVPRelease.Control
