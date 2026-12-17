import ExactCVP.ReleaseTinyScanPlaced

/-! # Placement of each ordinal at the same test and body -/

namespace CVPRelease.TinyScan

open LinftySVP.Algorithm (Memory bits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec digits solve)
open Tiny (leafCount)
open ScoreRAM (Traced)
open Edge (RowAt TableAt ExactRun Observed Log)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

variable {W : Window} {p : Ports} {n w a j L : ℕ} {C : Table n} {b : Vec n}
  {P : Program} {s z : State}

open LinftySVP.Algorithm (run_add)

/-- A breakpoint in the caller's actual run. -/
structure Here (P : Program) (s : State) (k pc : ℕ) (t : Text) (v : State) : Prop where
  path : run P k s = PMF.pure v
  live : v.halted = false
  loc : v.pc = pc
  code : At P v.pc (fragment ctl (lowered t) v.pc)

variable {t d : Text} {u v : State} {k pc : ℕ} {m : Memory}

theorem Here.left (h : Here P s k pc (.seq t d) u) : Here P s k pc t u :=
  ⟨h.path, h.live, h.loc, h.code.first⟩

theorem Here.right (h : Here P s k pc (.seq t d) u) (step : Steps W t u.mem m j) :
    ∃ v, Here P s (k+j) (pc+(lowered t).size) d v ∧ v.mem = m := by
  obtain ⟨v, mem, pos, live, spans⟩ := step u rfl
  have exec := (spans P h.live h.code.first _ le_rfl).run
  refine ⟨v, ⟨?_, live h.live, pos.trans (congrArg (· + (lowered t).size) h.loc),
    pos.symm ▸ h.code.second⟩, mem⟩
  rw [run_add, h.path, PMF.pure_bind, exec]

def testTick (n a : ℕ) := 6 + a*period n
def digitTick (n a : ℕ) := testTick n a + 1 + 2
def backTick (n a : ℕ) := digitTick n a + DigitRAM.ticks n + 2

theorem Here.enter (h : Here P s k pc loopText u) (on : 0 < u.mem 30) :
    ∃ v, Here P s (k+1) (pc+3) body v ∧ v.mem = u.mem := by
  have code : At P u.pc (fragment ctl (.whilePos 30 (lowered body)) u.pc) := h.code
  obtain ⟨head, _, inside, _⟩ := code.whileParts
  let v := testState 30 (u.pc+3) u
  have loc : v.pc = u.pc+3 := by
    simp [v, LinftySVP.Algorithm.Structured.testState_pc, on]
  refine ⟨v, ⟨?_, rfl, loc.trans (congrArg (· + 3) h.loc), loc.symm ▸ inside⟩, rfl⟩
  rw [run_add, h.path, PMF.pure_bind, test_run h.live head]

theorem Here.again (h : Here P s k pc loopText u) (on : 0 < u.mem 30)
    (step : Steps W body u.mem m j) :
    ∃ v, Here P s (k+1+j+2) pc loopText v ∧ v.mem = m.update ctl 1 := by
  obtain ⟨x, start, eq⟩ := h.enter on
  obtain ⟨y, mem, ypc, live, spans⟩ := step x eq
  have exec := (spans P start.live start.code _ le_rfl).run
  have code : At P u.pc (fragment ctl (.whilePos 30 (lowered body)) u.pc) := h.code
  have jump : At P y.pc [.const ctl 1, .jmpPos ctl u.pc] := by
    rw [ypc, start.loc, ← h.loc]
    exact code.whileParts.2.2.2
  let v := transfer ctl u.pc y
  have vp : v.pc = u.pc := transfer_pc ..
  refine ⟨v, ⟨?_, rfl, vp.trans h.loc, vp.symm ▸ h.code⟩, ?_⟩
  · rw [run_add, run_add, start.path, PMF.pure_bind, exec, PMF.pure_bind]
    exact run_transfer _ _ _ _ (live start.live) jump
  · rw [LinftySVP.Algorithm.Structured.transfer_mem, mem]

/-- This includes the final failed test. Each successful back edge returns
to PC + 6 and retains the completed contiguous prefix. -/
theorem test_at (l : Layout W p n) (h : Input p C b s.mem) (f : Fits w C b)
    (wide : width n w ≤ (W.env 0).width) (live : s.halted = false)
    (code : At P s.pc (program s.pc)) (ha : a ≤ leafCount n) :
    ∃ v, Here P s (testTick n a) (s.pc+6) loopText v ∧ Inv p C b a v.mem := by
  induction a with
  | zero =>
    have entry : Here P s 0 s.pc (.seq (block initOps) loopText) s :=
      ⟨rfl, live, rfl, At.first (show At P s.pc (fragment ctl (lowered text) s.pc) from code)⟩
    obtain ⟨m, init, start⟩ := init_exact l h
    obtain ⟨v, here, mem⟩ := entry.right init.steps
    rw [testTick, Nat.zero_mul, Nat.add_zero]
    exact ⟨v, here, mem.symm ▸ start⟩
  | succ a ih =>
    obtain ⟨u, here, inv⟩ := ih (Nat.le_of_succ_le ha)
    obtain ⟨m, step, done⟩ := body_exact l f wide ha inv
    obtain ⟨v, next, eq⟩ := here.again (inv.on ha) step.steps
    have len : testTick n (a+1) = testTick n a + 1 + bodyTicks n + 2 := by
      unfold testTick period
      rw [Nat.succ_mul]
      omega
    rw [len]
    exact ⟨v, next, eq.symm ▸ done.control l.toSeparate⟩

#print axioms Here.again
#print axioms test_at

end CVPRelease.TinyScan
