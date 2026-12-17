import ExactCVP.ReleaseTinyScanTrace

/-! # Transport of the prefix proof to the caller and first return -/

namespace CVPRelease.TinyScan

open LinftySVP.Algorithm (Memory bits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec digits solve)
open Tiny (leafCount)
open ScoreRAM (Traced)
open Edge (RowAt TableAt ExactRun Observed Log)

open LinftySVP.Algorithm (Instr deterministicState step run_one run_add run_halted step_deterministic)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open DigitRAM (WordTrace)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)

variable {p : Ports} {n w k d pc : ℕ} {C : Table n} {b : Vec n} {s v : State}
  {op : Instr} {P : Program}

structure Aligned (pc : ℕ) (s v : State) : Prop where
  pos : v.pc = pc + s.pc
  mem : v.mem = s.mem
  live : v.halted = false

theorem Aligned.advance (h : Aligned pc s v) (i : Instr) :
    Aligned pc (deterministicState s i) (deterministicState v (relocate pc i)) := by
  refine ⟨?_, ?_, rfl⟩
  · cases i <;> simp [deterministicState, FasterSVP.RAM.State.advance,
      FasterSVP.RAM.Instr.exec, relocate, h.pos, h.mem, Nat.add_assoc, apply_ite (pc + ·)]
  · cases i <;> simp [deterministicState, FasterSVP.RAM.State.advance,
      FasterSVP.RAM.Instr.exec, relocate, h.mem]

theorem Aligned.transfer (h : Aligned pc s v)
    (hit : P[v.pc]? = some (relocate pc op)) (ok : valid s.pc op = true)
    (read : ∀ x ∈ operands s.mem op, bits x ≤ d)
    (write : ∀ x, writeTarget s.mem op = some x → bits ((deterministicState s op).mem x) ≤ d) :
    run P 1 v = PMF.pure (deterministicState v (relocate pc op)) ∧
    (∀ x ∈ operands v.mem (relocate pc op), bits x ≤ d) ∧
    ∀ x, writeTarget v.mem (relocate pc op) = some x →
      bits ((deterministicState v (relocate pc op)).mem x) ≤ d := by
  refine ⟨(run_one ..).trans (step_deterministic _ _ _ h.live hit ?_ ?_), ?_, ?_⟩
  · cases op <;> first | cases ok | simp [relocate]
  · cases op <;> first | cases ok | simp [relocate]
  · rw [h.mem]
    cases op <;> exact read
  · rw [h.mem, (h.advance op).mem]
    cases op <;> exact write

def Inside (P : Program) (pc : ℕ) (v : State) (k : ℕ) :=
  ∀ j < k, ∀ u ∈ (run P j v).support, u.halted = false ∧ pc ≤ u.pc ∧ u.pc < pc+102

theorem transport (code : At P pc (program pc)) (h : Aligned pc s v)
    (tr : WordTrace (program 0) s k d) : WordTrace P v k d ∧ Inside P pc v k := by
  induction k generalizing s v with
  | zero => constructor <;> intro j hj <;> omega
  | succ k ih =>
    obtain ⟨_, i, fetch, det, read, write⟩ := tr 0 (Nat.succ_pos _) s
      ((PMF.mem_support_pure_iff _ _).mpr rfl)
    obtain ⟨hit, lt⟩ := relocated code fetch
    rw [← h.pos] at hit
    obtain ⟨one, ro, wo⟩ := h.transfer hit (valid_image fetch) read write
    have tail : WordTrace (program 0) (deterministicState s i) k d := by
      intro j hj u hu
      apply tr (j+1) (Nat.succ_lt_succ hj) u
      rwa [Nat.add_comm, run_add, det, PMF.pure_bind]
    obtain ⟨later, inner⟩ := ih (h.advance i) tail
    constructor
    · rw [Nat.add_comm]
      exact (WordTrace.single _ h.live hit one ro wo).append one later
    · rintro (_ | j) hj u hu
      · obtain rfl : u = v := (PMF.mem_support_pure_iff _ _).mp hu
        have := h.pos
        exact ⟨h.live, by omega, by omega⟩
      · apply inner j (Nat.lt_of_succ_lt_succ hj) u
        rwa [Nat.add_comm, run_add, one, PMF.pure_bind] at hu

/-- A jump target is relocated but the data width does not depend on the
caller's PC. No earlier prefix can already be at the continuation. -/
theorem word_safe (l : Separate p n) (h : Input p C b s.mem) (f : Fits w C b)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) :
    WordTrace P s (ticks n) (dataBits p n w 102) ∧ Inside P s.pc s (ticks n) := by
  let x : State := {s with pc := 0}
  have tr := at_zero (s := x) l h f live rfl
  exact transport (s := x) code ⟨rfl,rfl,live⟩ tr

#print axioms transport
#print axioms word_safe

end CVPRelease.TinyScan
