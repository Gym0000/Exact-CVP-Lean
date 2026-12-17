import ExactCVP.ReleaseClipRAMZero

/-!
# Countdown with a variable-time body

Only the bit length of the counter matters. The observed log covers the
physical tests, body and transfers, even when different iterations take
different branches.
-/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

open Chunks (blockLog indirect)
open Edge (Observed Log loopLog)
open ScoreRAM (Traced)

variable {W : Window} {s : Memory} {n : ℕ} {E : Finset ℕ}
  {b : Text} {reg : Fin 256} {I : ℕ → Memory → Prop}

theorem loop_trace {cost : ℕ → ℕ} {f : Fin n → Log}
    (room : ctl < W.hi) (ctrl : ctl ∈ E) (bound : n.size ≤ (W.env 0).width)
    (exitCost : cost 0 = 3)
    (count : ∀ a m, I a m → m reg.val = (a : ℤ))
    (stable : ∀ a m, I a m → I a (m.update ctl 1))
    (step : ∀ (i : Fin n) m, I (i.val+1) m →
      ∃ z k, Traced W b m z k E (f i) ∧ I i.val z ∧
        cost (i.val+1) = 1+k+2+cost i.val)
    (start : I n s) :
    ∃ z, Traced W (.whilePos reg b) s z (cost n) E (loopLog f n le_rfl) ∧ I 0 z := by
  suffices walk : ∀ a (ha : a ≤ n) m, I a m →
      ∃ z, Traced W (.whilePos reg b) m z (cost a) E (loopLog f a ha) ∧ I 0 z from
    walk n le_rfl s start
  intro a
  induction a with
  | zero =>
    intro _ m h
    have off : ¬ 0 < m reg.val := by rw [count _ _ h]; simp
    have word : bits (m reg.val) ≤ (W.env 0).width := by rw [count _ _ h]; exact Nat.zero_le _
    rw [exitCost]
    refine ⟨_, ⟨⟨Steps.whileDone off room word, (SameOutside.refl E m).update ctrl 1,
      prefixIn_whileDone off ctrl⟩, rfl, ?_⟩, stable _ _ h⟩
    rintro P x rfl live code
    have atLoop : At P x.pc (fragment ctl (.whilePos reg.val (lowered b)) x.pc) := by
      simpa only [Named.Stmt.lower, bank_address_zero] using code
    obtain ⟨head, exitAt, _, _⟩ := atLoop.whileParts
    let y := testState reg.val (x.pc+3) x
    have pc : y.pc = x.pc+1 := by simp [y, LinftySVP.Algorithm.Structured.testState_pc, off]
    have place : At P y.pc [.const ctl 1, .jmpPos ctl (x.pc + (lowered b).size + 5)] :=
      pc.symm ▸ exitAt
    exact (Chunks.Follows.jump head).append (test_run live head)
      (Chunks.Follows.transfer (s := y) rfl place)
  | succ a ih =>
    intro ha m h
    have on : 0 < m reg.val := by rw [count _ _ h]; omega
    have word : bits (m reg.val) ≤ (W.env 0).width := by
      rw [count _ _ h]
      exact (Nat.size_le_size ha).trans bound
    obtain ⟨u, k, body, next, rate⟩ := step ⟨a, ha⟩ m h
    obtain ⟨v, rest, done⟩ := ih (Nat.le_of_succ_le ha) _ (stable _ _ next)
    change cost (a+1) = 1+k+2+cost a at rate
    rw [rate]
    refine ⟨v, ⟨⟨Steps.whileMore on room word body.steps rest.steps,
      (body.frame.update ctrl 1).trans rest.frame,
      prefixIn_whileMore on ctrl body.steps body.writes rest.writes⟩, ?_, ?_⟩, done⟩
    · rw [loopLog, List.length_append, List.length_append, List.length_append,
        body.length, rest.length]
      simp only [List.length_cons, List.length_nil]
      omega
    rintro P x rfl live code
    have atLoop : At P x.pc (fragment ctl (.whilePos reg.val (lowered b)) x.pc) := by
      simpa only [Named.Stmt.lower, bank_address_zero] using code
    obtain ⟨head, _, atBody, atBack⟩ := atLoop.whileParts
    let y := testState reg.val (x.pc+3) x
    have pc : y.pc = x.pc+3 := by simp [y, LinftySVP.Algorithm.Structured.testState_pc, on]
    have placed : At P y.pc (fragment ctl (lowered b) y.pc) := pc.symm ▸ atBody
    obtain ⟨z, mem, zpc, running, spans⟩ := body.steps y rfl
    have back : At P z.pc [.const ctl 1, .jmpPos ctl x.pc] := by
      rw [zpc, pc]
      exact atBack
    let t := transfer ctl x.pc z
    have tm : t.mem = u.update ctl 1 := by rw [LinftySVP.Algorithm.Structured.transfer_mem, mem]
    have tp : t.pc = x.pc := transfer_pc ..
    have later := rest.accesses P t tm rfl (tp.symm ▸ code)
    have tail := (Chunks.Follows.transfer (running rfl) back).append
      (run_transfer P ctl x.pc z (running rfl) back) later
    have mid : run P (f ⟨a, ha⟩).length y = PMF.pure z := by
      rw [body.length]
      exact (spans P rfl placed _ le_rfl).run
    exact (Chunks.Follows.jump head).append (test_run live head)
      ((body.accesses P y rfl rfl placed).append mid tail)

#print axioms loop_trace

end CVPRelease.ClipRAM
