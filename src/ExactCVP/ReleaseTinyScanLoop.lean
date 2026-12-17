import ExactCVP.ReleaseTinyScanBody

/-! # The physical entry test, loop transfers and exit test -/

namespace CVPRelease.TinyScan

open LinftySVP.Algorithm (Memory bits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec digits solve)
open Tiny (leafCount)
open ScoreRAM (Traced)
open Edge (RowAt TableAt ExactRun Observed Log)


variable {W : Window} {p : Ports} {n w a j : ℕ} {C : Table n} {b : Vec n}
  {s u y : Memory}

variable {F : Finset ℕ} {r : Fin 256} {t : Text} {k q : ℕ} {f g : Log}

/-- One test and the exit transfer, including the clobber of control. -/
theorem traced_exit (off : ¬ 0 < s r.val) (room : ctl < W.hi)
    (wide : bits (s r.val) ≤ (W.env 0).width) (ctrl : ctl ∈ F) :
    Traced W (.whilePos r t) s (s.update ctl 1) 3 F [none,none,none] := by
  refine ⟨⟨Steps.whileDone off room wide, (SameOutside.refl F s).update ctrl 1,
    prefixIn_whileDone off ctrl⟩, rfl, ?_⟩
  rintro P v rfl live placed
  have code : At P v.pc (fragment ctl (.whilePos r.val (lowered t)) v.pc) := by
    simpa only [Named.Stmt.lower, bank_address_zero] using placed
  obtain ⟨head, exitAt, _, _⟩ := code.whileParts
  let x := testState r.val (v.pc+3) v
  have pc : x.pc = v.pc+1 := by simp [x, LinftySVP.Algorithm.Structured.testState_pc, off]
  have exitCode : At P x.pc [.const ctl 1, .jmpPos ctl (v.pc + (lowered t).size + 5)] :=
    pc.symm ▸ exitAt
  exact (Chunks.Follows.jump head).append (test_run live head)
    (Chunks.Follows.transfer (s := x) rfl exitCode)

/-- This rule tests the actual sign. It makes no assumption that the
initial guard already contains the number of passes. -/
theorem traced_more (on : 0 < s r.val) (room : ctl < W.hi)
    (wide : bits (s r.val) ≤ (W.env 0).width) (ctrl : ctl ∈ F)
    (one : Traced W t s u k F f)
    (tail : Traced W (.whilePos r t) (u.update ctl 1) y q F g) :
    Traced W (.whilePos r t) s y (1+k+2+q) F ([none] ++ (f ++ ([none,none] ++ g))) := by
  refine ⟨⟨Steps.whileMore on room wide one.steps tail.steps,
    (one.frame.update ctrl 1).trans tail.frame,
    prefixIn_whileMore on ctrl one.steps one.writes tail.writes⟩, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, one.length, tail.length]
    omega
  rintro P v rfl live placed
  have code : At P v.pc (fragment ctl (.whilePos r.val (lowered t)) v.pc) := by
    simpa only [Named.Stmt.lower, bank_address_zero] using placed
  obtain ⟨head, _, atBody, atBack⟩ := code.whileParts
  let x := testState r.val (v.pc+3) v
  have pc : x.pc = v.pc+3 := by simp [x, LinftySVP.Algorithm.Structured.testState_pc, on]
  have bodyCode : At P x.pc (fragment ctl (lowered t) x.pc) := pc.symm ▸ atBody
  have middle := one.accesses P x rfl rfl bodyCode
  obtain ⟨z, mem, zpc, runZ, spans⟩ := one.steps x rfl
  have backCode : At P z.pc [.const ctl 1, .jmpPos ctl v.pc] := by
    rw [zpc, pc]
    exact atBack
  let b := transfer ctl v.pc z
  have bm : b.mem = u.update ctl 1 := by rw [LinftySVP.Algorithm.Structured.transfer_mem, mem]
  have bp : b.pc = v.pc := transfer_pc ..
  have later := tail.accesses P b bm rfl (bp.symm ▸ placed)
  have jump := (Chunks.Follows.transfer (runZ rfl) backCode).append
    (run_transfer P ctl v.pc z (runZ rfl) backCode) later
  have det : run P f.length x = PMF.pure z := by
    rw [one.length]
    exact (spans P rfl bodyCode _ le_rfl).run
  exact (Chunks.Follows.jump head).append (test_run live head) (middle.append det jump)

/-- The proof indexes the remaining passes in descending order.
The physical ordinal and output addresses increase. -/
def passLog (p : Ports) (C : Table n) (b : Vec n) (i : Fin (leafCount n)) : Log :=
  bodyLog p C b i.rev.val

theorem loop_exact (l : Layout W p n) (fit : Fits w C b) (wide : width n w ≤ (W.env 0).width)
    (j : ℕ) (hj : j ≤ leafCount n) (h : Inv p C b (leafCount n - j) s) :
    ∃ u, Traced W loopText s u (j * period n + 3) (writes p n)
      (Edge.loopLog (passLog p C b) j hj) ∧ Inv p C b (leafCount n) u ∧ u ctl = 1 := by
  induction j generalizing s with
  | zero =>
    rw [Nat.sub_zero] at h
    have off : ¬ 0 < s 30 := by rw [h.off]; omega
    rw [Nat.zero_mul, Nat.zero_add, Edge.loopLog]
    exact ⟨_, traced_exit (r := 30) off l.room (h.test_width l) ctrl_mem,
      h.control l.toSeparate, by simp⟩
  | succ j ih =>
    have ha : leafCount n - (j+1) < leafCount n := by omega
    obtain ⟨v, step, next⟩ := body_exact l fit wide ha h
    rw [show leafCount n - (j+1) + 1 = leafCount n - j by omega] at next
    obtain ⟨z, tail, result⟩ := ih (Nat.le_of_succ_le hj) (next.control l.toSeparate)
    have len : (j+1)*period n + 3 = 1 + bodyTicks n + 2 + (j*period n + 3) := by
      rw [Nat.succ_mul, period]
      omega
    rw [len, Edge.loopLog]
    exact ⟨z, traced_more (r := 30) (h.on ha) l.room (h.test_width l) ctrl_mem step tail, result⟩

#print axioms traced_exit
#print axioms traced_more
#print axioms loop_exact

end CVPRelease.TinyScan
