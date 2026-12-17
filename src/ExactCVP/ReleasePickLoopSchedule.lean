import ExactCVP.ReleasePickLoopGuards

/-! # A single physical call site in the enclosing trace -/

namespace CVPRelease.PickLoop

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open CVP.Parameters (ell)
open PickScan
open ExpLoop (Exact)

open LinftySVP.Algorithm (run_add run_one deterministicState)
variable {m n i j H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}

variable {entry y z : State} {P : Program} {k : ℕ}

/-- The k-th zero-based visit enters pair at candidate k+1. -/
structure CallAt (P : Program) (entry y : State) (a : Fin m → Fraction) (d : Arrays)
    (p : Fraction) (xs : Fin m → ℚ) (s : ℚ) (n k : ℕ) : Prop where
  reached : run P (callClock xs s n k) entry = PMF.pure y
  site : y.pc = entry.pc+31
  live : y.halted = false
  code : At P y.pc (fragment ctl (lowered PickScan.pair) y.pc)
  args : PairInput a d p n (k+1) y.mem
  counters : Control n (k+1) (Pick.count n-(k+1)) y.mem
  previous : Best xs s n k y.mem

theorem call_at (l : Layout W d m (pairWidth (uniformBits a p n))) (hn : 0 < n)
    (sep : Apart d m writes) (hx : ∀ r, Represents (a r) (xs r)) (hs : Represents p s)
    (src : Source a d p n entry.mem) (live : entry.halted = false)
    (code : At P entry.pc (fragment ctl (lowered text) entry.pc)) (hk : k < Pick.count n) :
    ∃ y, CallAt P entry y a d p xs s n k := by
  obtain ⟨v, path, pc, awake, hv, head⟩ := guard_at l hn sep hx hs src live code hk.le
  have on : 0 < v.mem 46 := by rw [head.ctlWords.left]; omega
  have loopAt : At P v.pc (fragment ctl (.whilePos 46 (lowered visit)) v.pc) := by
    rw [pc]
    exact code.second
  obtain ⟨guard, _, atBody, _⟩ := loopAt.whileParts
  let x := testState 46 (v.pc+3) v
  have pos : x.pc = v.pc+3 := by simp [x, LinftySVP.Algorithm.Structured.testState_pc, on]
  have bodyAt : At P x.pc (fragment ctl (lowered visit) x.pc) := pos.symm ▸ atBody
  rw [show Pick.count n-k = Pick.count n-(k+1)+1 by omega] at head
  obtain ⟨u, step, control, f, _⟩ := next_exact (room_of_layout l) hn head.ctlWords
  obtain ⟨args, best⟩ := before_call hv sep head.best f control
  obtain ⟨y, mem, ptr, running, go⟩ := step x rfl
  have start : run P 1 v = PMF.pure x := LinftySVP.Layered.test_run awake guard
  have move : run P 3 x = PMF.pure y := (go P rfl bodyAt.first _ le_rfl).run
  refine ⟨y, ?_, ?_, running rfl, ?_, mem.symm ▸ args, mem.symm ▸ control, mem.symm ▸ best⟩
  · rw [callClock, run_add, path, PMF.pure_bind, run_add, start, PMF.pure_bind, move]
  · rw [ptr, pos, pc]; rfl
  · rw [ptr]
    exact bodyAt.second.first

/-- The actual strict test, including its destination, on the original host trajectory. -/
def DecisionAt (P : Program) (entry : State) (xs : Fin m → ℚ) (s : ℚ) (n k : ℕ) : Prop :=
  ∃ v, run P (returnClock xs s n k + 1) entry = PMF.pure v ∧
    v.pc = entry.pc+100 ∧ v.halted = false ∧ P[v.pc]? = some (.jmpPos 49 (entry.pc+103)) ∧
    v.mem 49 = (bestGap xs s n k : ℤ) - Pick.gap xs s n (k+1)

theorem decision_at (code : At P entry.pc (fragment ctl (lowered text) entry.pc))
    (path : run P (returnClock xs s n k) entry = PMF.pure z)
    (pc : z.pc = entry.pc + 99) (live : z.halted = false)
    (o : Output xs s n (k+1) z.mem) (b : Best xs s n k z.mem) :
    DecisionAt P entry xs s n k := by
  have fetch : P[z.pc]? = some (.sub 49 53 34) := by
    rw [pc]
    exact code 99 (by change 99 < 110; decide)
  let v := deterministicState z (.sub 49 53 34)
  have pos : v.pc = entry.pc+100 := by change z.pc+1 = _; rw [pc]
  refine ⟨v, ?_, pos, rfl, ?_, ?_⟩
  · rw [run_add, path, PMF.pure_bind, run_one, VarianceRAM.valid_step rfl live fetch]
  · rw [pos]
    exact code 100 (by change 100 < 110; decide)
  · change (z.mem.update 49 (z.mem 53 - z.mem 34)) 49 = _
    simp [b.gap, o.gap]

/-- Both scan schedules, the pair's own paid execution, and the signed
comparison are witnessed between successive outer guard clocks. -/
structure VisitAt (P : Program) (entry y z : State) (a : Fin m → Fraction) (d : Arrays)
    (p : Fraction) (xs : Fin m → ℚ) (s : ℚ) (n k : ℕ) : Prop where
  call : CallAt P entry y a d p xs s n k
  scans : PairSchedule P y a d p n (k+1)
    (Pick.lowerCut xs s n (k+1)) (Pick.upperCut xs s n (k+1))
  paid : Execution (searchWindow a d p n) PickScan.pair pairWrites P y z
    (callSteps xs s n (k+1)) (34+34*m) (entry.pc+110)
  returned : run P (returnClock xs s n k) entry = PMF.pure z
  pc : z.pc = entry.pc+99
  output : Output xs s n (k+1) z.mem
  stillBest : Best xs s n k z.mem
  test : DecisionAt P entry xs s n k

theorem visit_at (hn : 0 < n) (sep : Apart d m writes)
    (hx : ∀ r, Represents (a r) (xs r)) (hs : Represents p s)
    (src : Source a d p n entry.mem) (live : entry.halted = false)
    (code : At P entry.pc (fragment ctl (lowered text) entry.pc)) (hk : k < Pick.count n) :
    ∃ y z, VisitAt P entry y z a d p xs s n k := by
  obtain ⟨y, site⟩ := call_at (tight ..) hn sep hx hs src live code hk
  obtain ⟨z, ⟨out, _⟩, go⟩ := uniform_placed (i := k+1) hk (sep.sub pair_sub)
    hx hs site.args site.live
  obtain ⟨e, reads, _, _⟩ := go P site.code (entry.pc+110) (by rw [site.site]; omega)
  have pc : z.pc = entry.pc+99 := by rw [e.pc, site.site, pair_size]
  have ret : run P (returnClock xs s n k) entry = PMF.pure z := by
    rw [returnClock, run_add, site.reached, PMF.pure_bind]
    exact e.span.run
  have best := (after_call site.counters site.previous e.frame).2
  exact ⟨y, z, site, reads, e, ret, pc, out, best, decision_at code ret pc e.live out best⟩

/-- The single shared site supplies a new computed R in increasing index order. -/
def Timeline (P : Program) (entry : State) (a : Fin m → Fraction) (d : Arrays)
    (p : Fraction) (xs : Fin m → ℚ) (s : ℚ) (n : ℕ) : Prop :=
  ∀ k < Pick.count n, ∃ y z, VisitAt P entry y z a d p xs s n k

theorem trace (hn : 0 < n) (sep : Apart d m writes)
    (hx : ∀ r, Represents (a r) (xs r)) (hs : Represents p s)
    (src : Source a d p n entry.mem) (live : entry.halted = false) :
    ∃ z, Answer a d p xs s n z.mem ∧
      ∀ P, At P entry.pc (fragment ctl (lowered text) entry.pc) →
        ∀ L, entry.pc+110 ≤ L →
          Execution (searchWindow a d p n) text writes P entry z (fuel xs s n) (ticks m n) L ∧
          Budget a d p n P entry z (fuel xs s n) L ∧ Timeline P entry a d p xs s n := by
  obtain ⟨z, ans, go⟩ := text_placed hn sep hx hs src live
  refine ⟨z, ans, fun P code L lim => ?_⟩
  have e := go P code L lim
  exact ⟨e, budget sep src e, fun _ hk => visit_at hn sep hx hs src live code hk⟩

#print axioms call_at
#print axioms decision_at
#print axioms visit_at
#print axioms trace

end CVPRelease.PickLoop
