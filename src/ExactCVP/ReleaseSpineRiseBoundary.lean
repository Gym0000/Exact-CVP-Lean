import ExactCVP.ReleaseSpineRiseJoined

/-! # Boundary cases for arbitrary data -/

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

open NextNorm (Untouched)

theorem singleton (h : Chain d b sq p [f] 1 P entry z L) :
    run P 37 entry = PMF.pure z ∧ z.mem 217 = (d : ℤ) ∧ z.mem 218 = 0 ∧
    z.mem 170 = 0 ∧ z.mem 171 = p.num ∧ z.mem 172 = p.den ∧
    z.mem 174 = (n : ℤ) ∧ z.mem 175 = 1 ∧ z.mem 176 = (n : ℤ) ∧ Original z.mem ∧
    (∀ r, 257 ≤ r → r < d → Untouched P entry 37 r) ∧
    (∀ i < 37, ∀ e ∈ (run P i entry).support, ∀ dst src, P[e.pc]? = some (.load dst src) →
      (d : ℤ) ≤ e.mem src ∧ e.mem src < (d : ℤ)+6) ∧
    ∃ test arm : State, run P 26 entry = PMF.pure test ∧ test.mem 218 = 0 ∧
      run P 1 test = PMF.pure arm ∧ arm.pc = entry.pc+29 ∧
      (∀ i < 6, ∀ e ∈ (run P i test).support, ∀ dst src, P[e.pc]? ≠ some (.load dst src)) := by
  have result := h.finish (by decide)
  obtain ⟨ptr,count,offset,num,den,cols,orig,_⟩ := result.original h.schedule
  have stop := (result.terminal h.schedule).1.mpr rfl
  have cut := (result.terminal h.schedule).2.2.1.mp stop
  refine ⟨h.placed.exec.span.run,ptr,count,offset,num,den,cut.trans cols,stop,cols,orig,
    fun _ high less => h.placed.untouched high (.inl less),?_,?_⟩
  · intro i lt e he dst src get
    have a := h.placed.load lt he get
    exact ⟨a.1,by have := a.2.1; unfold top at this; omega⟩
  obtain ⟨head,start,ret,back,reach,pc,round,_⟩ := h.visit (show 0 < 1 by decide)
  obtain ⟨test,arm,branch⟩ := round.visit.dispatch
  have clock : run P 0 entry = PMF.pure head := reach
  have first : run P 1 entry = PMF.pure start := SpineRAM.join_run clock round.enter
  refine ⟨test,arm,SpineRAM.join_run first branch.reach,branch.loaded.count,branch.jump,
    by rw [branch.mode,ite_eq_left rfl,round.pc,pc],?_⟩
  intro i lt e he dst src get
  have on : e.halted = false := by
    have present : e ∈ (run P (25+i) start).support := by
      rw [LinftySVP.Algorithm.run_add,branch.reach,PMF.pure_bind]; exact he
    exact (round.visit.placed.exec.inside (by rw [ticks_zero]; omega) present).1
  have range := (branch.earlierReads i lt e he on _ get).2.1 dst src rfl
  change (d : ℤ) ≤ e.mem src ∧ e.mem src < (d : ℤ) at range
  omega

/-- The full cut does not imply an auxiliary call. The entire list can
consist of the original frame and nothing else. -/
theorem immediate_stop (h : Chain d b sq p (plan sq s n) (plan sq s n).length P entry z L)
    (stop : (Spine.call sq 0 s n).result.variance = none) :
    run P 37 entry = PMF.pure z ∧ Original z.mem ∧ z.mem 175 = 1 ∧
    (∀ q, 257 ≤ q → q < d → Untouched P entry 37 q) := by
  rw [SpineRAM.singleton_plan stop] at h
  obtain ⟨path,_,_,_,_,_,_,flag,_,out,no,_⟩ := singleton h
  exact ⟨path,out,flag,no⟩

/-- A zero first cut leaves two distinct visits at offset zero and rank n.
The later chronological row is an emit, even if it is also terminal. -/
theorem first_zero_cut (h : Chain d b sq p fs fs.length P entry z L)
    (pos : 0 < fs.length) (cut : fs[0].cut = 0) :
    ∃ (two : 1 < fs.length) (aux outer : State),
      run P (arrival fs fs.length 1 + 1 + ticks fs 1) entry = PMF.pure aux ∧
      run P (arrival fs fs.length 0 + 1 + ticks fs 0) entry = PMF.pure outer ∧
      run P 34 aux = PMF.pure outer ∧
      aux.mem 170 = 0 ∧ outer.mem 170 = 0 ∧ aux.mem 176 = (n : ℤ) ∧
      outer.mem 176 = (n : ℤ) ∧ aux.mem 179 = 1 ∧ Original outer.mem ∧
      outer.mem 174 = 0 ∧ outer.mem 175 = 0 ∧
      inputPair outer.mem = p ∧ inputPair aux.mem = NextNorm.pack fs[1].variance ∧
      targetPair aux.mem = target p n fs[0].result.index ∧
      ratio (targetPair aux.mem) = Pick.qSq (ratio p) n fs[0].result.index := by
  have first := h.schedule.head pos
  have start : fs[0].start = 0 := by rw [first]; rfl
  have last := h.finish pos
  have ne : fs[0].result.variance ≠ none := by
    intro eq
    have endAt := (h.schedule.ctx pos).terminal.mp eq
    rw [Frame.finish,start,cut] at endAt
    exact h.schedule.rank.ne endAt
  obtain ⟨two,edge,_⟩ := last.rows.adjacent h.schedule.trace 0 pos ne
  obtain ⟨_,_,aux,_,_,_,one,reachAux,_⟩ := h.visit two
  obtain ⟨_,_,outer,_,_,_,zero,reachOuter,_⟩ := h.visit pos
  obtain ⟨a,o,later,earlier,link,_,_,_,flag,_,pair,value⟩ := h.edge two
  obtain rfl : a = aux := ExpLoop.same_state (later.symm.trans reachAux)
  obtain rfl : o = outer := ExpLoop.same_state (earlier.symm.trans reachOuter)
  have ar := one.visit.one.result
  have emit := ar.emit h.schedule
  have orig := zero.visit.one.result
  have firstPair : inputPair o.mem = p := orig.loaded.pair
  have idx := orig.loaded.index
  rw [firstPair,idx,Int.toNat_natCast] at pair value
  have fin : fs[0].finish = 0 := by rw [Frame.finish,start,cut]
  exact ⟨two,a,o,reachAux,reachOuter,link,by rw [emit.start,fin]; rfl,
    by rw [orig.loaded.start,start]; rfl,by rw [emit.rank,Frame.remaining,fin,Nat.sub_zero],
    by rw [orig.loaded.cols,Frame.cols,start,Nat.sub_zero],emit.mode,orig.choice.original rfl,
    by rw [orig.loaded.cut,cut]; rfl,flag,firstPair,emit.current,pair,value⟩

/-- Re-entering the loop with the returned cursors is safe as well. -/
theorem empty (h : Chain d b sq p fs 0 P entry z L) :
    run P 3 entry = PMF.pure z ∧ z.mem = entry.mem.update ctl 1 ∧
    ∀ i < 3, ∀ e ∈ (run P i entry).support, ∀ dst src, P[e.pc]? ≠ some (.load dst src) := by
  refine ⟨h.placed.exec.span.run,?_,?_⟩
  · have hist := h.history
    generalize entry.mem = u, z.mem = v at hist ⊢
    cases hist; rfl
  · intro i lt e he dst src get
    have r := h.placed.load lt he get
    exact (Nat.not_lt.mpr r.2.2.1) r.2.2.2

#print axioms singleton
#print axioms immediate_stop
#print axioms first_zero_cut
#print axioms empty

end CVPRelease.SpineRise
