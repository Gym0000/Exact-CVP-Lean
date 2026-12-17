import ExactCVP.ReleaseTrimRAMCost

/-! Exact observations across both control paths, including the branch
transfer on the nonpositive arm. -/
namespace CVPRelease.TrimRAM
open LinftySVP.Algorithm.Structured (SameOutside Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm (Memory bits addressBits Program State run bits_add_bound bits_mul_bound bits_sub_bound)
open Edge (Observed Log loopLog loopLog_length)
open Chunks (Access Follows indirect blockLog)
open LinftySVP.Algorithm.Structured (At fragment testState testState_pc)
open RSA.Machine.Primitives

variable {W : Window} {s y : Memory} {c : Params} {u w k : ℕ} {f : Fin u → ℤ}

variable {r : Fin 256} {a b : Text} {E : Finset ℕ} {log : Log}

theorem observe_on (on : 0 < s r.val) (h : Observed a s log) :
    Observed (.ifPos r a b) s ([none] ++ log) := by
  intro P x mem live placed
  obtain ⟨head, _, _, branch⟩ := LinftySVP.Algorithm.Structured.Returning.if_parts placed
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  let z := testState r.val (x.pc+(lowered b).size+3) x
  have pc : z.pc = x.pc+(lowered b).size+3 := by simp [z, testState_pc, mem, on]
  exact (Follows.jump head).append (test_run live head) (h P z mem rfl (pc ▸ branch))

theorem observe_off (off : ¬0 < s r.val) (path : ExactRun W b s y k E)
    (h : Observed b s log) (len : log.length = k) :
    Observed (.ifPos r a b) s ([none] ++ (log ++ [none,none])) := by
  intro P x mem live placed
  obtain ⟨head, branch, back, _⟩ := LinftySVP.Algorithm.Structured.Returning.if_parts placed
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  let z := testState r.val (x.pc+(lowered b).size+3) x
  have pc : z.pc = x.pc+1 := by simp [z, testState_pc, mem, off]
  have here : At P z.pc (fragment ctl (lowered b) z.pc) := pc ▸ branch
  obtain ⟨v, _, pv, running, spans⟩ := path.steps z mem
  have code : At P v.pc [.const ctl 1, .jmpPos ctl (x.pc+(lowered b).size+3+(lowered a).size)] :=
    by simpa only [pv,pc] using back
  exact (Follows.jump head).append (test_run live head)
    ((h P z mem rfl here).append (len.symm ▸ (spans P rfl here _ le_rfl).run)
      (Follows.transfer (running rfl) code))

theorem observe_skip (s : Memory) : Observed .skip s [] :=
  fun _ _ _ _ _ _ lt => (Nat.not_lt_zero _ lt).elim

theorem observe_zero (s : Memory) (r : Fin 256) : Observed (block [.const r 0]) s [none] :=
  Observed.ops _ (by simp [lower]) rfl

/-- A loop whose body has only direct operands has an empty observation
at every tick, including every test and every back edge. -/
theorem loop_none (n j t : ℕ) (hj : j ≤ n) :
    loopLog (fun _ : Fin n => List.replicate t none) j hj =
      List.replicate (j*(t+3)+3) none := by
  induction j with
  | zero => simp [loopLog]
  | succ j ih =>
    rw [loopLog, ih, Nat.succ_mul]
    change List.replicate 1 _ ++ (List.replicate t _ ++
      (List.replicate 2 _ ++ List.replicate _ _)) = _
    rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add]
    congr 1
    omega

theorem power_accesses (l : Layout W c u w) (h : Input c f s) :
    Observed powerText s (List.replicate (powerTicks c) none) := by
  obtain ⟨m, init, start⟩ := power_init_exact l h
  have first : Observed (block powerInit) s (List.replicate 5 none) :=
    Observed.ops _ (by simp [powerInit, lower]) rfl
  rw [powerTicks, List.replicate_add, ← loop_none c.exp c.exp 2 le_rfl]
  apply first.seq init rfl
  apply Observed.countdown (W := W) (reg := r[21]) (I := BudgetGate.PowState c.exp)
    (E := BudgetGate.scratch) (ticks := 2) (fun _ => rfl) (fun _ _ inv => inv.rem)
    _ (fun _ _ _ inv => double_exact l inv) _ start
  · intro j y v
    refine ⟨v.le, ?_, ?_, ?_⟩ <;>
      simp [Finsupp.update_apply, show ctl = 256 from rfl, v.one, v.rem, v.acc]
  · intro i y _
    exact Observed.ops _ (by simp [BudgetGate.doubleOps, lower]) rfl

theorem cut_accesses (l : Layout W c u w) (h : Cursor c f 0 (survivors c f) s) :
    Observed cutText s (List.replicate (cutTicks c (survivors c f).length) none) := by
  let os : Ops := [.sub r[46] r[41] r[22]]
  have hi := l.room
  have wc : bits (s 41) ≤ (W.env 0).width := by
    rw [h.count]
    exact address_word ((seen_le ..).trans l.count)
  have wp : bits (s 22) ≤ (W.env 0).width := by rw [h.ready.cap]; exact l.budget.pow (by omega)
  have safe : safeBlock W os s := by
    simp [os, safeBlock, safeOp, lower, Op.instruction, memoryAddresses, operands, wc, wp]
    omega
  have first := ExactRun.ofBlock _ safe
    (by simp [os, writesIn, lower, Op.writeAddress, mem_scanRegs] : writesIn scanRegs os s)
  have log : Observed (block os) s [none] := Observed.ops _ (by simp [os, lower]) rfl
  have diff : evalBlock os s 46 =
      ((survivors c f).length : ℤ) - ((2^c.exp : ℕ) : ℤ) := by
    simp [os, evalBlock, lower, Op.eval, Finsupp.update_apply, h.count, h.ready.cap]
  rw [cutTicks, List.replicate_add]
  apply log.seq first rfl
  split
  · exact observe_off (r := r[46]) (by change ¬0 < evalBlock os s 46; omega)
      (skip_exact W _ scanRegs) (observe_skip _) rfl
  · exact observe_on (r := r[46]) (by change 0 < evalBlock os s 46; omega) (observe_zero _ _)

#print axioms power_accesses
#print axioms cut_accesses
end CVPRelease.TrimRAM
