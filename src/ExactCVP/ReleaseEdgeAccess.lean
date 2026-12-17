import ExactCVP.ReleaseEdgeMemory

/-!
# Indirect access schedules at arbitrary placements

Use the existing opcode observer from `Chunks`. Every tick has an entry,
so `none` precludes any indirect read or write. The observer has no role in
the program. Its log describes all states in the support of each prefix.
-/

namespace CVPRelease.Edge

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Chunks (Access Follows indirect blockLog follows_block)

abbrev Log := List (Option Access)

/-- Each successful test visits the next lower index, then transfers back.
The failed test and its exit transfer have no indirect accesses. -/
def loopLog {n : ℕ} (f : Fin n → Log) : (j : ℕ) → j ≤ n → Log
  | 0, _ => [none, none, none]
  | j+1, hj => [none] ++ (f ⟨j, hj⟩ ++ ([none, none] ++ loopLog f j (Nat.le_of_succ_le hj)))

theorem loopLog_length {n ticks : ℕ} {f : Fin n → Log}
    (len : ∀ i, (f i).length = ticks) (j : ℕ) (hj : j ≤ n) :
    (loopLog f j hj).length = j * (ticks + 3) + 3 := by
  induction j with
  | zero => simp [loopLog]
  | succ j ih =>
    rw [loopLog, List.length_append, List.length_append, List.length_append, len, ih, Nat.succ_mul]
    simp only [List.length_cons, List.length_nil]
    omega

/-- Universal placement contract for a list of indirect-access observations. -/
def Observed (t : Text) (m : Memory) (l : Log) : Prop :=
  ∀ (P : Program) (s : State), s.mem = m → s.halted = false →
    At P s.pc (fragment ctl (lowered t) s.pc) → Follows P s l

namespace Observed

variable {W : Window} {t b : Text} {m u : Memory} {l r : Log} {E : Finset ℕ} {ticks : ℕ}

theorem seq (first : Observed t m l) (path : ExactRun W t m u ticks E)
    (len : l.length = ticks) (rest : Observed b u r) : Observed (.seq t b) m (l ++ r) := by
  intro P s hm live code
  obtain ⟨z, mem, pc, running, spans⟩ := path.steps s hm
  have runFirst := (spans P live code.first _ le_rfl).run
  exact (first P s hm live code.first).append (len.symm ▸ runFirst)
    (rest P z mem (running live) (pc ▸ code.second))

theorem ops (os : Ops) (det : ∀ op ∈ os, ∀ a, op.lower bank 0 ≠ .fairBit a)
    (log : blockLog os m = l) : Observed (block os) m l := by
  intro P s hm live code
  rw [← log, ← hm]
  exact follows_block os det live code

/-- Follow a descending loop without relying on a trace of an abstract
evaluator. Each recursive call starts at the actual back-edge state. -/
theorem countdown {reg : Fin 256} {n : ℕ} {f : Fin n → Log} {I : ℕ → Memory → Prop}
    (len : ∀ i, (f i).length = ticks)
    (counter : ∀ j s, I j s → s reg.val = (j : ℤ))
    (stable : ∀ j s, I j s → I j (s.update ctl 1))
    (step : ∀ j s, j < n → I (j+1) s → ∃ z, ExactRun W b s z ticks E ∧ I j z)
    (body : ∀ (i : Fin n) s, I (i.val+1) s → Observed b s (f i))
    (start : I n m) : Observed (.whilePos reg b) m (loopLog f n le_rfl) := by
  intro P s hm live placed
  have initial : I n s.mem := hm.symm ▸ start
  suffices loop : ∀ j (hj : j ≤ n) (v : State), I j v.mem → v.halted = false →
      At P v.pc (fragment ctl (lowered (.whilePos reg b)) v.pc) →
      Follows P v (loopLog f j hj) from loop n le_rfl s initial live placed
  intro j
  induction j with
  | zero =>
    intro _ v inv running code
    have atLoop : At P v.pc (fragment ctl (.whilePos reg.val (lowered b)) v.pc) := by
      simpa only [Named.Stmt.lower, bank_address_zero] using code
    obtain ⟨head, exitAt, _, _⟩ := atLoop.whileParts
    let x := testState reg.val (v.pc+3) v
    have off : ¬0 < v.mem reg.val := by rw [counter _ _ inv]; simp
    have pc : x.pc = v.pc+1 := by simp [x, testState_pc, off]
    have exitCode : At P x.pc [.const ctl 1, .jmpPos ctl (v.pc + (lowered b).size + 5)] :=
      pc.symm ▸ exitAt
    exact (Chunks.Follows.jump head).append (test_run running head)
      (Chunks.Follows.transfer (s := x) rfl exitCode)
  | succ j ih =>
    intro hj v inv running code
    have atLoop : At P v.pc (fragment ctl (.whilePos reg.val (lowered b)) v.pc) := by
      simpa only [Named.Stmt.lower, bank_address_zero] using code
    obtain ⟨head, _, atBody, atBack⟩ := atLoop.whileParts
    let x := testState reg.val (v.pc+3) v
    have on : 0 < v.mem reg.val := by rw [counter _ _ inv]; omega
    have pc : x.pc = v.pc+3 := by simp [x, testState_pc, on]
    have bodyCode : At P x.pc (fragment ctl (lowered b) x.pc) := pc.symm ▸ atBody
    have middle := body ⟨j, hj⟩ v.mem inv P x rfl rfl bodyCode
    obtain ⟨a, path, next⟩ := step j v.mem hj inv
    obtain ⟨y, mem, ypc, runY, spans⟩ := path.steps x rfl
    have backCode : At P y.pc [.const ctl 1, .jmpPos ctl v.pc] := by
      rw [ypc, pc]
      exact atBack
    let z := transfer ctl v.pc y
    have zmem : z.mem = a.update ctl 1 := by rw [transfer_mem, mem]
    have zpc : z.pc = v.pc := transfer_pc ..
    have later := ih (Nat.le_of_succ_le hj) z (zmem.symm ▸ stable j a next) rfl (zpc.symm ▸ code)
    have tail := (Chunks.Follows.transfer (runY rfl) backCode).append
      (run_transfer P ctl v.pc y (runY rfl) backCode) later
    have runBody : run P (f ⟨j, hj⟩).length x = PMF.pure y := by
      rw [len]
      exact (spans P rfl bodyCode _ le_rfl).run
    exact (Chunks.Follows.jump head).append (test_run running head) (middle.append runBody tail)

end Observed

#print axioms Observed.countdown

end CVPRelease.Edge
