import ExactCVP.ReleaseSpineRAMRuns

/-! # Reaching the two subroutine sites inside one placed iteration -/

namespace CVPRelease.SpineRAM

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open PickScan (Fraction)
open WindowStep (Input inputBits)
open NextNorm (pack entryBits payloadBits Handoff FrameCall)
open Spine (Frame plan)

variable {n a d b j k l L F : ℕ} {s : ℚ} {p : Fraction} {u v w : Memory}
  {C : Cache n} {W : Window} {sq : Fin n → ℚ} {f g : Frame n} {fs : List (Frame n)}
  {entry z : State} {P : Program}

open LinftySVP.Algorithm (run_add)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open NextNorm (Untouched)

theorem join_run {mid : State} (h : run P k entry = PMF.pure mid)
    (g : run P j mid = PMF.pure z) : run P (k+j) entry = PMF.pure z := by
  rw [run_add, h, PMF.pure_bind, g]

/-- At a positive rank the branch enters the single 191-instruction
fragment two instructions after the loop header is reached. -/
structure Invocation (a : ℕ) (sq : Fin n → ℚ) (s : ℚ) (C : Cache n) (b : ℕ)
    (f : Frame n) (p : Fraction) (P : Program) (header src ret : State) (L : ℕ) : Prop where
  reach : run P 2 header = PMF.pure src
  pc : src.pc = header.pc+9
  input : Input a f.start C p src.mem
  live : src.halted = false
  site : At P src.pc (NextNorm.program src.pc)
  work : NextNorm.Placed a f.start C p (f.data sq) f.variance P src ret L
  handoff : Handoff sq s C b f src.mem ret.mem
  budget : NextNorm.Budget a f.start C p P src ret (callFuel sq C f p) L (entryBits C b)
  returned : run P (2+callFuel sq C f p) header = PMF.pure ret
  returnPC : ret.pc = header.pc+200

/-- The exact moment just after the flag test on the fall-through path. -/
def reloadTime (sq : Fin n → ℚ) (C : Cache n) (f : Frame n) (p : Fraction) :=
  1 + (selectFuel sq C f p + (19+1))

structure Update (W : Window) (a d j : ℕ) (sq : Fin n → ℚ) (C : Cache n)
    (f g : Frame n) (p : Fraction) (P : Program) (header src ret back : State) (L : ℕ) : Prop where
  reach : run P (reloadTime sq C f p) header = PMF.pure src
  pc : src.pc = header.pc+220
  live : src.halted = false
  site : At P src.pc (NextNorm.reloadProgram src.pc)
  row : WordsAt src.mem (top d j) (record f p)
  current : Input a f.start C p src.mem
  cut : src.mem 51 = (f.cut : ℤ)
  flag : src.mem 55 = 0
  offset : src.mem 211 + src.mem 51 = (g.start : ℤ)
  pair : NextNorm.readPair src.mem = pack g.variance
  copy : Span W L P src ret 3
  writes : WritePrefix P src 3 NextNorm.reloadWrites
  frame : SameOutside NextNorm.reloadWrites src.mem ret.mem
  returnPC : ret.pc = header.pc+223
  awake : ret.halted = false
  fresh : Input a g.start C (pack g.variance) ret.mem
  resume : run P 4 ret = PMF.pure back

variable {header start back : State}

theorem invocation (high : 257 ≤ a) (hn : 0 < n)
    (one : Round W a d j sq s C b f p header.mem v)
    (reach : run P 1 header = PMF.pure start) (mem : start.mem = header.mem)
    (site : start.pc = header.pc+3) (live : start.halted = false)
    (code : At P start.pc (fragment ctl (lowered body) start.pc))
    (lim : header.pc+228 ≤ L) :
    ∃ src ret, Invocation a sq s C b f p P header src ret L := by
  have sel : At P start.pc (fragment ctl (lowered select) start.pc) := code.first
  obtain ⟨head, _, _, yes⟩ := Returning.if_parts sel
  let src := testState 205 (start.pc+6) start
  have go : run P 1 start = PMF.pure src := test_run live head
  have pos : 0 < start.mem 205 := by rw [mem, one.start.1.input.rank]; omega
  have pc : src.pc = start.pc+6 := by
    simp [src, LinftySVP.Algorithm.Structured.testState_pc, pos]
  have x : Input a f.start C p src.mem := mem.symm ▸ one.start.1.input
  have here : At P src.pc (NextNorm.program src.pc) := by rw [pc]; exact yes
  obtain ⟨ret, pass, good⟩ := (one.start.2.paid hn).call a high src x rfl
  obtain ⟨work, time⟩ := good P here L (by omega)
  have arrive := join_run reach go
  refine ⟨src, ret, arrive, by omega, x, rfl, here, work, pass, time,
    join_run arrive work.execution.span.run, ?_⟩
  rw [work.execution.pc, NextNorm.text_size, pc, site]

theorem update (lay : Layout a d n) (hj : j ≤ n)
    (one : Round W a d j sq s C b f p header.mem v) (edge : Spine.Follows f g)
    (reach : run P 1 header = PMF.pure start) (mem : start.mem = header.mem)
    (site : start.pc = header.pc+3) (live : start.halted = false)
    (code : At P start.pc (fragment ctl (lowered body) start.pc))
    (lim : header.pc+228 ≤ L)
    (finish : run P (roundFuel sq C f p) header = PMF.pure back) :
    ∃ src ret, Update W a d j sq C f g p P header src ret back L := by
  obtain ⟨x, w, wr, arm⟩ := one.stages
  have step := arm.openCut (by rw [edge.variance]; simp)
  obtain ⟨m', reload, eq⟩ := step.updated
  obtain ⟨sel, sm, spc, son, sgo⟩ := wr.selected.path.steps start mem
  have sp : sel.pc = header.pc+200 := by rw [spc, select_size, site]
  have first := (sgo P live code.first L (by rw [select_size]; omega)).run
  have after : At P sel.pc (fragment ctl (lowered (.seq save advance)) sel.pc) := by
    rw [spc]; exact code.second
  obtain ⟨atFlag, fm, fpc, fon, fgo⟩ := wr.savePath.steps sel sm
  have fp : atFlag.pc = header.pc+219 := by rw [fpc, save_size, sp]
  have second := (fgo P (son live) after.first L (by rw [save_size]; omega)).run
  have last : At P atFlag.pc (fragment ctl (lowered advance) atFlag.pc) := by
    rw [fpc]; exact after.second
  obtain ⟨test, fall, _, _⟩ := Returning.if_parts last
  let src := testState 55 (atFlag.pc+6) atFlag
  have jump : run P 1 atFlag = PMF.pure src := test_run (fon (son live)) test
  have arrive : run P (reloadTime sq C f p) header = PMF.pure src :=
    join_run reach (join_run first (join_run second jump))
  have pos : src.pc = atFlag.pc+1 := by
    simp [src, LinftySVP.Algorithm.Structured.testState_pc, fm, step.flag]
  have here : At P src.pc (NextNorm.reloadProgram src.pc) := by rw [pos]; exact fall
  obtain ⟨ret, rm, rpc, ron, rgo⟩ := reload.steps src fm
  have paid := rgo P rfl here L (by change src.pc+3 ≤ L; omega)
  have retPC : ret.pc = header.pc+223 := by
    change ret.pc = src.pc+3 at rpc
    omega
  have hn : 0 < n := edge.removes.trans_le (g.cut_le.trans (Nat.sub_le ..))
  have out := after_save_output lay hj (wr.selected.invoke hn).2.1 wr.savePath.frame
  have payload := out.payload (wr.selected.invoke hn).2.2.ctx
  have pair := (payload.proper g.variance edge.variance).2.1
  have input : Input a g.start C (pack g.variance) m' := by
    have reduced := step.next g edge
    rw [eq] at reduced
    have keep (i : ℕ) (hi : i ≠ 256) : m' i = (m'.update ctl 1) i := by
      simp [show ctl = 256 from rfl, Finsupp.update_apply, hi]
    have high := lay.high
    exact ⟨(keep _ (by decide)).trans reduced.rank, (keep _ (by decide)).trans reduced.base,
      (keep _ (by decide)).trans reduced.offset, (keep _ (by decide)).trans reduced.num,
      (keep _ (by decide)).trans reduced.den,
      cache_keep reduced.resident (fun _ lo _ => keep _ (by omega))⟩
  have srcMem : src.mem = w := fm
  refine ⟨src, ret, arrive, by omega, rfl, here, srcMem.symm ▸ wr.row,
    srcMem.symm ▸ out.input, srcMem.symm ▸ payload.lower, by rw [srcMem, step.flag], ?_,
    by rw [srcMem, NextNorm.pair_eq pair], paid,
    reload.writes P src fm rfl here, ?_, retPC, ron rfl, rm.symm ▸ input, ?_⟩
  · rw [srcMem, out.input.offset, payload.lower, edge.start, Frame.finish, Nat.cast_add]
  · rw [srcMem, rm]; exact reload.frame
  · have duration : roundFuel sq C f p = reloadTime sq C f p + 3 + 4 := by
      rw [roundFuel, bodyFuel, armFuel, edge.variance, reloadTime]
      simp only [Option.isSome_some, ite_true]
      omega
    rwa [duration, run_add, join_run arrive paid.run, PMF.pure_bind] at finish

#print axioms reloadTime
#print axioms invocation
#print axioms update

end CVPRelease.SpineRAM
