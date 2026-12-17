import ExactCVP.ReleaseCenterRAMLive

/-!
# Space for arbitrary initial scratch

Only the addresses in the certified write prefix can increase sparse
memory. A load's value is bounded using its next arithmetic instruction.
The checked liveness of products bounds their full results before
any subsequent operation. Only sums and differences need a carry bit.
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

open LinftySVP.Algorithm (bits_add_bound bits_sub_bound)

variable {P : Program} {s z : State} {k cells d : ℕ}
  {states : ℕ → State} {ops : ℕ → Instr}

private theorem step_size {m : Memory} {i : Instr} (pc : ℕ) (ok : allowed i = true)
    (bound : InstructionBounds cells d m i)
    (mul : ∀ r a b, i = .mul r a b → bits (m a * m b) ≤ d)
    (load : ∀ r p, i = .load r p → bits ((i.exec pc m).2 r) ≤ d) (a : ℕ) :
    (i.exec pc m).2 a = m a ∨ bits ((i.exec pc m).2 a) ≤ d+1 := by
  have upd (r : ℕ) (v : ℤ) (hv : bits v ≤ d+1) :
      (m.update r v) a = m a ∨ bits ((m.update r v) a) ≤ d+1 := by
    by_cases e : a = r
    · right
      simpa [e] using hv
    · left
      simp [Finsupp.update_apply, e]
  cases i with
  | const r v => exact upd r v (bound.2.trans (by omega))
  | add r l b => exact upd r _ (bits_add_bound _ _ bound.2.2.2.1 bound.2.2.2.2)
  | sub r l b => exact upd r _ (bits_sub_bound _ _ bound.2.2.2.1 bound.2.2.2.2)
  | mul r l b =>
    exact upd r _ ((mul r l b rfl).trans (Nat.le_succ _))
  | ediv r l b =>
    have div : bits (m l / m b) ≤ bits (m l) := Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)
    exact upd r _ ((div.trans bound.2.2.2.1).trans (by omega))
  | emod r l b =>
    apply upd r (m l % m b)
    by_cases hz : m b = 0
    · rw [hz, Int.emod_zero]
      exact bound.2.2.2.1.trans (Nat.le_succ _)
    have nonneg := Int.emod_nonneg (m l) hz
    have lt := Int.emod_lt (m l) hz
    have le : (m l % m b).natAbs ≤ (m b).natAbs := by omega
    exact (Nat.size_le_size le).trans (bound.2.2.2.2.trans (Nat.le_succ _))
  | load r p =>
    by_cases e : a = r
    · subst a
      exact .inr ((load r p rfl).trans (by omega))
    · left
      change (m.update r _) a = _
      simp [Finsupp.update_apply, e]
  | jmpPos => exact Or.inl rfl
  | _ => cases ok

theorem changed_bits (tr : PriceTrace P s z k states ops)
    (code : At P s.pc (fragment ctl (lowered text) s.pc))
    (data : LocalPrefix P s.pc 76 s k cells d) (exitPc : z.pc = s.pc + 76)
    (j : ℕ) (hj : j ≤ k) (a : ℕ) :
    (states j).mem a = s.mem a ∨ bits ((states j).mem a) ≤ d+1 := by
  induction j with
  | zero => rw [tr.start]; exact .inl rfl
  | succ j ih =>
    obtain ⟨_, _, _, i, fetch, ok, bound, after⟩ := data j hj _ (tr.support (by omega))
    have step := tr.next j hj
    rw [← Option.some.inj (fetch.symm.trans (tr.fetch j hj))] at step
    have load (r p : ℕ) (e : i = .load r p) :
        bits ((i.exec (states j).pc (states j).mem).2 r) ≤ d := by
      obtain ⟨inside, next, read, use⟩ := after r p e
      have pc : (states (j+1)).pc = (states j).pc+1 := by rw [step, e]; rfl
      have later : j+1 < k := by
        refine lt_of_le_of_ne hj fun eq => ?_
        rw [eq, tr.finish, exitPc] at pc
        omega
      have live := (data _ later _ (tr.support hj)).1
      rw [← pc] at read
      have small := uses_bits use (data.bounds _ later _ (tr.support hj) live _ read)
      rw [step] at small
      exact small
    rw [step]
    change (i.exec (states j).pc (states j).mem).2 a = _ ∨
      bits ((i.exec (states j).pc (states j).mem).2 a) ≤ _
    have mul (r l b : ℕ) (e : i = .mul r l b) :
        bits ((states j).mem l * (states j).mem b) ≤ d :=
      product_size code tr data exitPc j hj r l b
        ((Option.some.inj ((tr.fetch j hj).symm.trans fetch)).trans e)
    rcases step_size _ ok bound mul load a with same | small
    · rw [same]
      exact ih (by omega)
    · exact .inr small

theorem prefix_space (tr : PriceTrace P s z k states ops)
    (code : At P s.pc (fragment ctl (lowered text) s.pc))
    (data : LocalPrefix P s.pc 76 s k cells d) (exitPc : z.pc = s.pc + 76)
    (j : ℕ) (hj : j ≤ k) :
    space (states j).mem ≤ space s.mem + 17*(d+11) := by
  rw [← writes_card]
  apply ExpLoop.space_changes (d := d+1)
  intro a
  by_cases hit : a ∈ writes
  · rcases changed_bits tr code data exitPc j hj a with same | small
    · exact .inl same
    · refine .inr ⟨hit, ?_, small⟩
      rw [mem_writes] at hit
      exact Nat.size_le_size (show a ≤ 256 by omega)
  · exact .inl (data.stores.frame j hj _ (tr.support hj) a hit)

theorem peak_bound (tr : PriceTrace P s z k states ops)
    (code : At P s.pc (fragment ctl (lowered text) s.pc))
    (data : LocalPrefix P s.pc 76 s k cells d) (exitPc : z.pc = s.pc + 76) :
    z.peak ≤ max s.peak (space s.mem + 17*(d+11)) := by
  suffices ∀ j ≤ k, (states j).peak ≤ max s.peak (space s.mem + 17*(d+11)) by
    rw [← tr.finish]
    exact this k le_rfl
  intro j hj
  induction j with
  | zero => rw [tr.start]; exact le_max_left ..
  | succ j ih =>
    have current := prefix_space tr code data exitPc (j+1) hj
    rw [tr.next j hj] at current ⊢
    exact max_le (ih (by omega)) (current.trans (le_max_right ..))

#print axioms changed_bits
#print axioms peak_bound

end CVPRelease.CenterRAM

