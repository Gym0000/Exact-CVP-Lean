import ExactCVP.ReleaseAuxRatePlaced

/-! # Exact deterministic selector traces on both dispatch arms -/

namespace CVPRelease.AuxRate

open LinftySVP.Algorithm (Program State Memory run)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open ForestLoop (cursor AtPC)

abbrev Event (a : Frame) := Exit (List a.batch.Row)

/-- A link between two particular physical exits. -/
structure Selection (a : Frame) (P : Program) (x y : Event a) : Prop where
  value : y.value = a.D.select x.value
  output : a.D.Handoff a.batch.base (cursor x.state) x.value y.state.mem
  placed : Guest.Placed P x.state.pc (AuxFinish.program x.state.pc)
  path : Path AuxFinish.caller P x.state y.state
    (a.D.writes a.batch.base (cursor x.state) x.value) (y.ticks-x.ticks) a.finish
  ordered : x.ticks ≤ y.ticks

variable {a : Frame} {w : Layer a} {v u z : State} {P : Program} {k b : ℕ}

theorem Selection.library {x y : Event a} (s : Selection a P x y)
    (live : x.state.halted = false) :
    let E := a.D.writes a.batch.base (cursor x.state) x.value
    let j := y.ticks-x.ticks
    (∃ W, Runs W AuxFinish.caller x.state.mem j E (fun m => m = y.state.mem)) ∧
    PrefixIn AuxFinish.caller x.state.mem j E ∧ SameOutside E x.state.mem y.state.mem ∧
    WritePrefix P x.state j E ∧ DenomRAM.Billed P x.state y.state j ∧
    ∀ i ≤ j, ∀ t ∈ (run P i x.state).support, SameOutside E x.state.mem t.mem :=
  s.path.library live s.placed AuxFinish.clean

def boundary (a : Frame) (old : Memory) :=
  AtPC a.batch old a.step (a.pc+271+3175) 0

theorem select (sz : Sizes a b) {old : Memory} (saved : a.D.Saved a.next old)
    (x : Event a) (mem : x.value ∈ a.raw.support) (ready : boundary a old x.value x.state)
    (site : Guest.Placed P x.state.pc (AuxFinish.program x.state.pc)) :
    ∃ t j, j ≤ a.finish ∧ run P j x.state = PMF.pure t ∧ t.time ≤ x.state.time+a.finish ∧
      AuxFinish.Done a.batch a.D old a.step (a.pc+3931) (a.D.select x.value) t ∧
      Selection a P x ⟨a.D.select x.value,t,x.ticks+j⟩ := by
  have recd : a.D.Saved (a.batch.base-8) old := by
    rw [show a.batch.base-8 = a.next from Nat.add_sub_cancel ..]
    exact saved
  obtain ⟨mid,t,j,e⟩ := AuxFinish.placed ready.2 recd site
  have small := (sz.each x.value mem).1
  have le : 24+j ≤ a.finish := by
    have ticks := e.ticks_le.trans (AuxFinish.clock_mono x.state.pc a.m a.batch.n
      ready.2.upper (AuxFinish.count_le ready.2) small)
    rw [ready.1] at ticks
    exact ticks
  have time : t.time ≤ x.state.time+a.finish := by
    have paid := (e.paid_within ready.2 small).time
    rw [ready.1] at paid
    exact paid
  refine ⟨t,24+j,le,e.path.path,time,e.done ready.2 recd ready.1,
    rfl,e.result,site,?_,Nat.le_add_right ..⟩
  simp only [Nat.add_sub_cancel_left]
  exact ⟨⟨_,e.actual⟩,e.path.path,le,time,e.path.live⟩

/-- A refinement of the walk with an intermediate forest distribution.
The exact prefix duration is added back to each final exit. -/
theorem Prepared.traced (q : Prepared w P v u z k) (sz : Sizes a b) :
    ∃ μ ν : Returns a,
      Stage P z (a.forest w.ports P.length) a.raw (boundary a z.mem) μ ∧
      Result a P v z.mem (a.forest w.ports P.length + (a.batch.slots+1)*Unit b)
        ((a.batch.slots+1)*Extra b + a.batch.count*a.step) (ν.map (Exit.after k)) ∧
      ∀ y ∈ ν.support, ∃ x ∈ μ.support, Selection a P x y := by
  have h := q.start
  have site := q.site
  unfold AuxWalk.program at site
  have hi := h.saved.high
  obtain ⟨μ,forest,_⟩ := ForestSwitch.execute (x := a.args) (A := a.A)
    (t := a.t) (Q := a.Q) (mode := false) (b := w.ports) (ForestArgs.emit_valid h.rank)
    h.index a.xs (hi.trans (Nat.le_add_right ..)) h.input h.clean h.count h.table
    h.live (Compile.placed_left site)
  have loc : ForestSwitch.exitPC false z.pc = z.pc+3175 := by
    rw [ForestSwitch.end_eq,ForestSwitch.length];rfl
  rw [loc,h.pc] at forest
  change Stage P z (a.forest w.ports P.length) a.raw (boundary a z.mem) μ at forest
  have suffix := Compile.placed_right site
  rw [show (ForestSwitch.program false z.pc).length = 3175 from ForestSwitch.length ..,
    h.pc] at suffix
  obtain ⟨ν,stage,links,laws⟩ := AuxFinish.continue_stage (C := a.finish) forest a.D.select
    (AuxFinish.Done a.batch a.D z.mem a.step (a.pc+3931)) (Selection a P) (by
      intro x hx ready
      have mem : x.value ∈ a.raw.support := by
        rw [← forest.law]
        exact (PMF.mem_support_map_iff ..).mpr ⟨_,hx,rfl⟩
      exact select sz h.saved x mem ready (by rw [ready.1];exact suffix))
  have result : Result a P v z.mem (a.chart+a.publish+(a.forest w.ports P.length+a.finish))
      a.growth (ν.map (Exit.after k)) := by
    refine ⟨⟨(stage.segment.prepend q.path.run).weaken (Nat.add_le_add_right q.path.bound _),
      ?_,?_⟩,?_,?_⟩
    · erw [PMF.map_comp]
      exact stage.law
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
      obtain ⟨done,time⟩ := stage.post x hx
      exact ⟨done,(time.trans (Nat.add_le_add_right q.path.time _)).trans_eq (Nat.add_assoc ..)⟩
    · erw [PMF.map_comp]
      exact laws _ (AuxFinish.readPair a.batch.n) (fun rs => (rs,a.D.select rs))
        fun _ _ _ l => Prod.ext l.output.controller.read l.output.read
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
      exact (stage.post x hx).1.limit.trans_eq a.frontier
  have bound : a.chart+a.publish+(a.forest w.ports P.length+a.finish) ≤
      a.forest w.ports P.length + (a.batch.slots+1)*Unit b :=
    (a.split w.ports P.length).trans_le (Nat.add_le_add_left (estimate sz).charge _)
  exact ⟨μ,ν,forest,result.mono bound (estimate sz).growth,links⟩

#print axioms AuxFinish.caller
#print axioms Selection.library
#print axioms select
#print axioms Prepared.traced
end CVPRelease.AuxRate
