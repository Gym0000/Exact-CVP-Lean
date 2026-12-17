import ExactCVP.ReleaseRiseLoopTrace

/-! # A single record and two different visits with offset zero -/
namespace CVPRelease.RiseLoop

open LinftySVP.Algorithm (Program State run)
open LinftySVP.Algorithm.Structured (At)
open SpineLaw (Table terminal Width)
open CVPRelease.Flow (Exit)
open RSA.RAM.Lib
open CVPBase (gsLengthSq)

variable {m n k unit : ℕ} {x : Input m n} {P body : Program}
  {entry z : State} {xs : Table}

/-- The slot can contain arbitrary instructions, including halt. Neither
an emission rule nor any entry condition for the slot is needed. -/
theorem no_aux (h : Start x entry) (site : At P entry.pc (program body entry.pc))
    (one : entry.mem 218 = 1) :
    ∃ z, run P 37 entry = PMF.pure z ∧
      Complete x P body entry 0 (PMF.pure ⟨terminal,z,37⟩) ∧
      Output x body entry 0 terminal z ∧
      z.mem 164 = entry.mem 217 ∧ z.mem 167 = entry.mem 217 ∧ z.mem 168 = 1 ∧
      z.mem 174 = (n : ℤ) ∧ z.mem 175 = 1 ∧
      (∀ i, 257 ≤ i → z.mem i = entry.mem i) ∧
      ∀ N, run P (37+N) entry = run P N z := by
  have last : 0+1 = x.frames.length := by
    have count : entry.mem 218 = (x.frames.length : ℤ) := h.output.count
    omega
  obtain ⟨s,b⟩ := booted h (sites site)
  have ready := b.head h 0 x.length.1 last
  obtain ⟨z,f⟩ := finish h (sites site) ready
  have go : run P 37 entry = PMF.pure z := SpineRAM.join_run b.path.run_eq f.run.1
  have out := f.output ready
  have stop := (out.current.terminal h.schedule).1.mpr last
  have cut := (out.current.terminal h.schedule).2.2.1.mp stop
  have tr : Traversal x P body entry 0 terminal z 37 := ⟨s,4,.first last b,f,rfl⟩
  have paid : z.time ≤ entry.time + cost x body 0 entry.pc := by
    rw [cost,partialCost,← last]
    simp only [Nat.zero_add,Nat.sub_self,Nat.zero_mul,Nat.add_zero]
    exact (f.run.2.2.trans (Nat.add_le_add_right b.path.paid _)).trans_eq (Nat.add_assoc ..)
  have limit : 37 ≤ cost x body 0 entry.pc :=
    Nat.le_of_add_le_add_left ((PublicCopy.live_ticks (H:=P) (s:=entry) (k:=37)
      (by rw [go,PMF.mem_support_pure_iff]) out.live).trans paid)
  have path : Flow.Segment P entry (cost x body 0 entry.pc) (PMF.pure ⟨terminal,z,37⟩) := by
    have a := (Flow.at_entry P z terminal).prepend go
    rw [PMF.pure_map] at a
    exact a.weaken limit
  have all : Complete x P body entry 0 (PMF.pure ⟨terminal,z,37⟩) := by
    refine ⟨h,site,path,?_,?_⟩
    · rw [PMF.pure_map,x.dist_last last]
    · intro y hy
      obtain rfl := (PMF.mem_support_pure_iff ..).mp hy
      exact ⟨tr,paid⟩
  obtain ⟨u,scan,jump⟩ := f.path
  have eq (i : ℕ) (keep : 257 ≤ i ∨ 140 ≤ i ∧ i ≤ 169) : z.mem i = s.mem i := by
    rw [jump.same]
    exact SpineRise.preserved scan.frame i (by omega)
  have ptr : entry.mem 217 = (x.firstFree : ℤ) := h.output.cursor
  refine ⟨z,go,all,out,by rw [eq 164 (by decide),b.cursor,ptr],
    by rw [eq 167 (by decide),b.addr,ptr],(eq 168 (by decide)).trans b.count,
    cut.trans (out.current.loaded.cols.trans (by rw [x.first]; rfl)),stop,?_,?_⟩
  · intro i l
    exact (eq i (.inl l)).trans (b.path.frame i (by
      simp only [bootWrites,Finset.mem_insert,Finset.mem_singleton]; omega))
  · intro N; rw [LinftySVP.Algorithm.run_add,go,PMF.pure_bind]

theorem full_cut (h : Start x entry) (cut : (Projector.step x.A x.variance n).cut.val = n) :
    entry.mem 218 = 1 := by
  have stop : (Spine.call (gsLengthSq x.A) 0 x.variance n).result.variance = none := by
    rw [SpineLaw.initial_step]; exact (Projector.step_none_iff ..).mpr cut
  rw [h.output.count,SpineRAM.singleton_plan stop]
  rfl

theorem two_visits (h : Start x entry) (cut : (Projector.step x.A x.variance n).cut.val = 0) :
    1 < x.frames.length := by
  obtain ⟨g,gs,eq,_⟩ := SpineLaw.zero_first x.t (SpineLaw.confidence n)
    h.positive h.variance cut
  rw [Input.frames,eq,List.length_cons,List.length_cons]
  omega

/-- Extract the final call immediately preceding the original header.
The back edge is followed by precisely the 33 instructions of the exit. -/
theorem Traversal.last_turn (tr : Traversal x P body entry unit xs z k)
    (hi : 1 < x.frames.length) :
    ∃ a child s u e w, Trail x P body entry unit 1 hi child s a ∧
      Turn x P body entry unit 0 hi child s u e w ∧
      Finish x P body entry unit w z ∧ e.value = xs ∧
      k = a + (scanTicks x 1 + (e.ticks+1)) + 33 := by
  obtain ⟨w,b,prev,last,rfl⟩ := tr
  cases prev with
  | first len _ => omega
  | step before turn => exact ⟨_,_,_,_,_,_,before,turn,last,rfl,rfl⟩

/-- An initial zero cut preserves the full child rank. The auxiliary and
original visits both have offset zero. Only the former executes the body. -/
theorem zero_first (h : Start x entry) (tr : Traversal x P body entry unit xs z k)
    (cut : (Projector.step x.A x.variance n).cut.val = 0) :
    let hi := two_visits h cut
    ∃ a child s u e w, Trail x P body entry unit 1 hi child s a ∧
      Turn x P body entry unit 0 hi child s u e w ∧
      u.mem 170 = 0 ∧ u.mem 176 = (n : ℤ) ∧ u.mem 179 = 1 ∧ u.mem 218 = 1 ∧
      SpineRise.targetPair u.mem =
        SpineRise.target x.seed n (Projector.step x.A x.variance n).index ∧
      e.value = xs ∧ Width n xs ∧ run P 33 w = PMF.pure z ∧
      z.mem 170 = 0 ∧ z.mem 174 = 0 ∧ z.mem 175 = 0 ∧ z.mem 176 = (n : ℤ) ∧
      z.mem 179 = 0 ∧ z.mem 218 = 0 := by
  intro hi
  obtain ⟨a,child,s,u,e,w,prev,t,last,value,_⟩ := tr.last_turn hi
  have p := t.request.parent
  have out := tr.output h
  have fin : (x.frames[0]'x.length.1).finish = 0 := by
    rw [x.first,Spine.Frame.finish,Spine.Frame.cut,SpineLaw.initial_step,cut]
    rfl
  have width := out.width
  rw [SpineLaw.rank,cut,Nat.sub_zero] at width
  have flag := out.current.loaded.flag
  rw [p.follows.variance] at flag
  refine ⟨a,child,s,u,e,w,prev,t,by rw [p.start,fin]; rfl,
    by rw [p.rank,Spine.Frame.remaining,fin,Nat.sub_zero],p.mode,t.request.current.loaded.count,
    ?_,value,width,last.run.1,?_,?_,flag,?_,out.mode.2.2,out.current.loaded.count⟩
  · rw [p.exactPair,x.first,SpineLaw.initial_step]; rfl
  · rw [out.current.loaded.start,x.first]; rfl
  · rw [out.current.loaded.cut,x.first,Spine.Frame.cut,SpineLaw.initial_step,cut]; rfl
  · rw [out.current.loaded.cols,x.first]; rfl

#print axioms no_aux
#print axioms zero_first
end CVPRelease.RiseLoop
