import ExactCVP.ReleaseSpineRiseBudget

/-! # Live return, physical dispatch, and reuse at the back edge -/

namespace CVPRelease.SpineRise

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open PickScan (Fraction power)
open Spine (Frame plan)
open SpineRAM (top record actual Stored)
variable {n b i j d lo hi : ℕ} {u v w : Memory} {p q : Fraction} {W : Window}
  {sq : Fin n → ℚ} {s : ℚ} {f g : Frame n} {fs : List (Frame n)}
variable {k L T : ℕ} {entry z e : State} {P : Program} {x : Text}

open LinftySVP.Algorithm (run_add)
open SpineRAM (join_run)

variable {hj : j < fs.length}

/-- After 25 instructions the two cursors and all seven current fields
are already present. The next real instruction sees the new length. -/
structure Dispatch (d : ℕ) (p : Fraction) (fs : List (Frame n)) (j : ℕ)
    (hj : j < fs.length) (P : Program) (entry test arm z : State) : Prop where
  reach : run P 25 entry = PMF.pure test
  atTest : test.pc = entry.pc+25
  live : test.halted = false
  loaded : Loaded d j fs[j] (actual p j fs[j]) test.mem
  fetch : P[test.pc]? = some (.jmpPos 218 (entry.pc+31))
  jump : run P 1 test = PMF.pure arm
  memory : arm.mem = test.mem
  awake : arm.halted = false
  mode : arm.pc = if j = 0 then entry.pc+26 else entry.pc+31
  original : j = 0 → At P arm.pc (fragment ctl (lowered original) arm.pc)
  parent : 0 < j → At P arm.pc (fragment ctl (lowered parent) arm.pc)
  returnRun : run P (optTicks fs j) test = PMF.pure z
  currentReads : AtSteps P 25 entry (Inside (top d j) (top d (j+1)))
  earlierReads : AtSteps P (optTicks fs j) test (Inside (lower d j) (upper d j))

structure Visit (d b : ℕ) (p : Fraction) (fs : List (Frame n)) (j : ℕ)
    (hj : j < fs.length) (P : Program) (entry z : State) (L : ℕ) : Prop where
  one : Step (window d n b) d p fs j hj entry.mem z.mem
  placed : Placed d n b (lower d j) (top d (j+1)) text P entry z (ticks fs j) (stepBound n) L
  dispatch : ∃ test arm, Dispatch d p fs j hj P entry test arm z

theorem Step.dispatch (one : Step (window d n b) d p fs j hj entry.mem z.mem)
    (exec : Placed d n b (lower d j) (top d (j+1)) text P entry z (ticks fs j) (stepBound n) L) :
    ∃ test arm, Dispatch d p fs j hj P entry test arm z := by
  obtain ⟨w,first,loaded,second⟩ := one.split
  have here : At P entry.pc (program entry.pc) := exec.site
  obtain ⟨get,orig,aux⟩ := sites here
  obtain ⟨t, mem, pc, on, go⟩ := first.steps entry rfl
  have pc' : t.pc = entry.pc+25 := pc
  have limit := exec.limit
  rw [text_size] at limit
  have c : At P entry.pc (fragment ctl (lowered current) entry.pc) := here.first
  have last : At P t.pc (fragment ctl (lowered opt) t.pc) := by rw [pc]; exact here.second
  have reach := (go P exec.live c L (by rw [current_size]; omega)).run
  have ret : run P (optTicks fs j) t = PMF.pure z := by
    have run := exec.exec.span.run
    rw [ticks,run_add,reach,PMF.pure_bind] at run
    exact run
  rw [← pc'] at get
  let a := testState 218 (entry.pc+31) t
  have mode : a.pc = if j = 0 then entry.pc+26 else entry.pc+31 := by
    simp only [a, LinftySVP.Algorithm.Structured.testState_pc, mem, loaded.count, pc']
    split <;> split <;> omega
  have read := first.watch P entry rfl exec.live c L (by rw [current_size]; omega)
  have before := second.watch P t mem (on exec.live) last L (by change t.pc+45 ≤ L; omega)
  refine ⟨t,a,reach,pc',on exec.live,mem.symm ▸ loaded,get,test_run (on exec.live) get,
    rfl,rfl,mode,?_,?_,ret,fun i lt v hv l op f => (read i lt v hv l op f).1,
    fun i lt v hv l op f => (before i lt v hv l op f).1⟩
  · intro eq; rw [mode,ite_eq_left eq]; exact orig
  · intro pos; rw [mode,ite_eq_right pos.ne']; exact aux

theorem Step.place (h : Schedule sq p fs b)
    (one : Step (window d n b) d p fs j hj entry.mem v) (live : entry.halted = false) :
    ∃ z, z.mem = v ∧ ∀ P, At P entry.pc (program entry.pc) → ∀ L, entry.pc+70 ≤ L →
      Visit d b p fs j hj P entry z L := by
  obtain ⟨z,eq,go⟩ := one.path.place checked (by rw [text_size]; decide) (ticks_le h hj) live
  subst v
  exact ⟨z,rfl,fun P code L lim => ⟨one, go P code L lim, one.dispatch (go P code L lim)⟩⟩

/-- A reusable step from any still-live prefix. No assumption is made on
the already consumed rows' old low-register copies. -/
theorem placed (h : Schedule sq p fs b) (high : 257 ≤ d)
    (hj : j < fs.length) (rd : Ready d p fs (j+1) entry.mem) (live : entry.halted = false) :
    ∃ z, Result d p fs j hj z.mem ∧ ∀ P, At P entry.pc (program entry.pc) →
      ∀ L, entry.pc+70 ≤ L → Visit d b p fs j hj P entry z L := by
  obtain ⟨v,one⟩ := step h high hj rd
  obtain ⟨z,eq,go⟩ := one.place h live
  subst v
  exact ⟨z,one.result,go⟩

theorem Visit.resume (h : Visit d b p fs j hj P entry z L) (r : ℕ) :
    run P (ticks fs j+r) entry = run P r z := h.placed.exec.continue_run _

variable {header back : State}

/-- A visit bracketed by the actual loop test and the paid two-instruction
back edge. The same code is used at every ordinal. -/
structure Round (d b : ℕ) (p : Fraction) (fs : List (Frame n)) (j : ℕ)
    (hj : j < fs.length) (P : Program) (header entry z back : State) (L : ℕ) : Prop where
  enter : run P 1 header = PMF.pure entry
  pc : entry.pc = header.pc+3
  mem : entry.mem = header.mem
  visit : Visit d b p fs j hj P entry z L
  leave : run P 2 z = PMF.pure back
  site : back.pc = header.pc
  live : back.halted = false
  control : back.mem = z.mem.update ctl 1
  span : Span (window d n b) L P header back (roundTicks fs j)
  result : Result d p fs j hj back.mem

theorem Step.round (h : Schedule sq p fs b) (high : 257 ≤ d)
    (one : Step (window d n b) d p fs j hj header.mem v) (live : header.halted = false)
    (site : At P header.pc (loopProgram header.pc)) (lim : header.pc+75 ≤ L) :
    ∃ entry z back, back.mem = v.update ctl 1 ∧ Round d b p fs j hj P header entry z back L := by
  have here : At P header.pc (fragment ctl (.whilePos 218 (lowered text)) header.pc) := site
  obtain ⟨head, _, body, edge⟩ := here.whileParts
  let e := testState 218 (header.pc+3) header
  have on : 0 < header.mem 218 := by rw [one.ready.count]; omega
  have pc : e.pc = header.pc+3 := by
    simp [e, LinftySVP.Algorithm.Structured.testState_pc, on]
  have inside : At P e.pc (program e.pc) := pc ▸ body
  have cap := room d n b
  have test : Span (window d n b) L P header e 1 := Steps.testSpan live head (by omega)
    (by have := cap.reg; omega) (by rw [one.ready.count]; exact cap.rank (hj.trans_le h.length))
  obtain ⟨z, mem, go⟩ := Step.place (entry := e) h one rfl
  have visit := go P inside L (by omega)
  have loc := visit.placed.exec.pc
  have tail : At P z.pc [.const ctl 1, .jmpPos ctl header.pc] := by
    rw [loc,pc]; exact edge
  let back := transfer ctl header.pc z
  have backMem : back.mem = z.mem.update ctl 1 :=
    LinftySVP.Algorithm.Structured.transfer_mem ..
  have ret : Span (window d n b) L P z back 2 :=
    Steps.transferSpan visit.placed.exec.live tail (by omega) cap.reg
  refine ⟨e,z,back,by rw [backMem,mem],test.run,pc,rfl,visit,ret.run,transfer_pc ..,
    rfl,backMem,(test.join visit.placed.exec.span).join ret,?_⟩
  rw [backMem,mem]
  exact one.result.control high

#print axioms Step.dispatch
#print axioms placed
#print axioms Step.round

end CVPRelease.SpineRise
