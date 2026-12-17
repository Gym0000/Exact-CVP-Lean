import ExactCVP.ReleaseTinyScanPositions

/-! # Breakpoints and exact states at both physical subcalls -/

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

/-- Instruction offsets refer to the same caller and entry state on every pass.
The jump at PC + 6 enters the body at PC + 9. -/
structure Calls (p : Ports) (w : ℕ) (C : Table n) (b : Vec n) (a : ℕ)
    (P : Program) (s d u r y : State) : Prop where
  digitEntry : Here P s (digitTick n a) (s.pc+11) DigitRAM.text d
  digitArgs : DigitRAM.Args p.free n a d.mem
  digitRun : run P (DigitRAM.ticks n) d = PMF.pure u
  digitEnd : Here P s (digitTick n a + DigitRAM.ticks n) (s.pc+35) (block backOps) u
  offsets : DigitRAM.Output p.free n a u.mem
  moves : run P 2 u = PMF.pure r
  solveEntry : Here P s (backTick n a) (s.pc+37) BackRAM.backText r
  solveArgs : BackRAM.Input (ports p n a) n C b (digits n a) r.mem
  count : r.mem 220 = (leafCount n : ℤ)
  solveRun : run P (BackRAM.backTicks n n) r = PMF.pure y
  solveEnd : Here P s (backTick n a + BackRAM.backTicks n n) (s.pc+94) (block advanceOps) y
  solved : BackRAM.Solved (ports p n a) n (payload n w) C b (digits n a) y.mem
  previous : Rows p C b a y.mem
  saved : y.mem 220 = u.mem 220

theorem Here.segment {k j pc : ℕ} {u v : State} {t d : Text}
    (start : Here P s k pc t u) (finish : Here P s (k+j) a d v) :
    run P j u = PMF.pure v := by
  have det := finish.path
  rwa [LinftySVP.Algorithm.run_add, start.path, PMF.pure_bind] at det

/-- The subcall arguments include no free changes at either boundary. -/
theorem calls_at (l : Layout W p n) (h : Input p C b s.mem) (f : Fits w C b)
    (wide : width n w ≤ (W.env 0).width) (live : s.halted = false)
    (code : At P s.pc (program s.pc)) (ha : a < leafCount n) :
    ∃ d u r y, Calls p w C b a P s d u r y := by
  obtain ⟨v, test, inv⟩ := test_at l h f wide live code ha.le
  obtain ⟨x, start, mx⟩ := test.enter (inv.on ha)
  have ready : Ready p C b a x.mem := mx.symm ▸ inv.ready
  obtain ⟨m, setup, arg⟩ := digit_args l ready ha
  obtain ⟨d, entry, md⟩ := start.left.left.right setup.steps
  obtain ⟨q, path, out⟩ := DigitRAM.exact_run (l.digit ha wide) arg
  have first := (setup.enlarge moves_sub).seq (path.enlarge (digit_sub (a := a)))
  obtain ⟨u, second, mu⟩ := start.left.right first.steps
  have digitEnd : Here P s (digitTick n a + DigitRAM.ticks n) (s.pc+35) (block backOps) u := by
    rw [digitTick, Nat.add_assoc (testTick n a + 1)]
    exact second.left
  subst q
  have mid := ready.keep l.toSeparate ha first.frame
  obtain ⟨j, moves, args, count⟩ := back_args l mid ha out
  obtain ⟨r, solveEntry, mr⟩ := second.right moves.steps
  have backStart : Here P s (backTick n a) (s.pc+37) BackRAM.backText r := by
    rw [backTick, digitTick, Nat.add_assoc (testTick n a + 1)]
    exact solveEntry
  subst j
  have bw : BackRAM.width n (payload n w) 1 ≤ (W.env 0).width :=
    (Nat.le_add_left ..).trans wide
  obtain ⟨e, pass, result⟩ := BackRAM.back_exact (l.back ha) le_rfl args (f.small a) bw
  have both := first.seq ((moves.enlarge moves_sub).seq (pass.enlarge back_sub))
  obtain ⟨y, finish, my⟩ := start.right both.steps
  subst e
  have backEnd : Here P s (backTick n a + BackRAM.backTicks n n) (s.pc+94)
      (block advanceOps) y := by
    simp only [backTick, digitTick, Nat.add_assoc]
    simp only [Nat.add_assoc] at finish
    exact finish
  have hi := (l.back ha).outHigh
  have kept := pass.frame 220 (by rw [BackRAM.mem_writes]; omega)
  have digitStart : Here P s (digitTick n a) (s.pc+11) DigitRAM.text d := entry
  exact ⟨d,u,r,y, digitStart, md.symm ▸ arg, digitStart.segment digitEnd, digitEnd,
    out, digitEnd.segment backStart, backStart, args, count, backStart.segment backEnd,
    backEnd, result, (ready.keep l.toSeparate ha both.frame).rows,
    kept.trans (moves.frame 220 (by decide))⟩

theorem first (l : Layout W p n) (h : Input p C b s.mem) (f : Fits w C b)
    (wide : width n w ≤ (W.env 0).width) (live : s.halted = false)
    (code : At P s.pc (program s.pc)) :
    ∃ d u r y, Calls p w C b 0 P s d u r y ∧
      (u.mem 220).toNat = leafCount n ∧
      (∀ i : Fin n, u.mem (p.free+i.val) = -(Tiny.window i.val : ℤ)) ∧
      RowAt y.mem (base p n) (candidate C b 0) := by
  obtain ⟨d,u,r,y,c⟩ := calls_at l h f wide live code (MixedRadix.count_pos n)
  refine ⟨d,u,r,y,c,c.offsets.bound,fun i => (c.offsets.values i).trans
    (DigitRAM.zero_digit i), ?_⟩
  simpa only [ports, cursor, Nat.zero_mul, Nat.add_zero, candidate] using c.solved.values

#print axioms calls_at
#print axioms first

end CVPRelease.TinyScan
