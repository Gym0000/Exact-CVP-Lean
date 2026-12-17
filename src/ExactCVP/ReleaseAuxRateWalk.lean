import ExactCVP.ReleaseAuxRateUniform

/-! # A placed client at the live forest boundary

There is one physical exit distribution. Its observed pair relates the
actual preserved raw cells to the selected table on the same execution.
-/

namespace CVPRelease.AuxRate

open LinftySVP.Algorithm (Program State Memory run)
open ForestLoop (Batch cursor)
open FreshForest (Ports reader)
open FlagImage (Stage Local)
open CVPRelease.Flow (Exit)
open CVP

abbrev Returns (a : Frame) := PMF (Exit (List a.batch.Row))

/-- The inputs to the stochastic suffix. The conditional reader premise
is vacuous in the empty case. -/
structure Start (a : Frame) (p : Ports) (s : State) : Prop where
  rank : 0 < a.n
  index : a.i = (Projector.step a.A a.Q a.n).index
  input : ForestArgs.Input a.args s.mem
  clean : Guest.Clean a.args.f s.mem
  count : s.mem 150 = (a.xs.length:ℤ)
  table : ∀ h : 0 < a.xs.length,
    FreshForest.Shared false a.batch p (reader a.args a.A a.t a.Q a.xs h) s.mem
  saved : a.D.Saved a.next s.mem
  live : s.halted = false
  pc : s.pc = a.pc+271

/-- The pre-forest memory is retained as a parameter even when a
deterministic prefix is included in the observation bound. -/
structure Result (a : Frame) (P : Program) (s : State) (old : Memory)
    (cost growth : ℕ) (μ : Returns a) : Prop where
  stage : Stage P s cost (a.raw.map a.D.select)
    (AuxFinish.Done a.batch a.D old a.step (a.pc+3931)) μ
  pair : μ.map (AuxFinish.readPair a.batch.n) = a.raw.map (fun rs => (rs,a.D.select rs))
  limit : ∀ e ∈ μ.support, cursor e.state ≤ a.f + growth

variable {a : Frame} {b c g d h : ℕ} {p : Ports} {s u : State}
  {P : Program} {old : Memory} {μ : Returns a}

theorem Result.mono (r : Result a P s old c g μ) (cost : c ≤ d) (space : g ≤ h) :
    Result a P s old d h μ :=
  ⟨⟨r.stage.segment.weaken cost, r.stage.law, fun e he =>
    ⟨(r.stage.post e he).1, (r.stage.post e he).2.trans (Nat.add_le_add_left cost _)⟩⟩,
    r.pair, fun e he => (r.limit e he).trans (Nat.add_le_add_left space _)⟩

theorem Result.before (r : Result a P u old c g μ) (pre : Local P s u d) :
    ∃ ν, Result a P s old (d+c) g ν := by
  obtain ⟨k,hk,run⟩ := pre.run
  refine ⟨_, ⟨(r.stage.segment.prepend run).weaken (Nat.add_le_add_right hk _), ?_, ?_⟩, ?_, ?_⟩
  · erw [PMF.map_comp]
    exact r.stage.law
  · intro e he
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp he
    obtain ⟨post,time⟩ := r.stage.post x hx
    exact ⟨post, (time.trans (Nat.add_le_add_right pre.time _)).trans_eq (Nat.add_assoc ..)⟩
  · erw [PMF.map_comp]
    exact r.pair
  · intro e he
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp he
    exact r.limit x hx

/-- Executing the original 3660 instructions at the caller's address. -/
theorem walk (start : Start a p s)
    (site : Guest.Placed P s.pc (AuxWalk.program s.pc)) :
    ∃ μ, Result a P s s.mem (a.forest p P.length + a.finish) a.growth μ := by
  have hi : 265 ≤ a.next := start.saved.high
  have saved : a.D.Saved (a.args.f-8) s.mem := by
    change a.D.Saved (a.next+8-8) _
    rw [Nat.add_sub_cancel]
    exact start.saved
  obtain ⟨μ,stage,pair⟩ := AuxWalk.execute (x := a.args) (A := a.A) (t := a.t)
    (Q := a.Q) (xs := a.xs) (D := a.D) (b := p)
    (ForestArgs.emit_valid start.rank) start.index (hi.trans (Nat.le_add_right ..))
    start.input start.clean start.count start.table saved start.live site
  rw [start.pc] at stage
  refine ⟨μ,stage,pair,fun e he => ?_⟩
  exact (stage.post e he).1.limit.trans_eq a.frontier

theorem physical (sz : Sizes a b) (start : Start a p s)
    (site : Guest.Placed P s.pc (AuxWalk.program s.pc)) :
    ∃ μ, Result a P s s.mem (a.forest p P.length + (a.batch.slots+1)*selection b)
      ((a.batch.slots+1)*Extra b + a.batch.count*a.step) μ := by
  obtain ⟨μ,r⟩ := walk start site
  exact ⟨μ, r.mono (Nat.add_le_add_left (estimate sz).finish _) (estimate sz).growth⟩

/-- Every exit returns both physical arrays and their live pointers.
The root width conclusion applies to the raw table, including duplicates. -/
theorem Result.ports (r : Result a P s old c g μ) (sz : Sizes a b)
    (e : Exit (List a.batch.Row)) (he : e ∈ μ.support) :
    let z := e.state
    let rs := AppendRoots.readback a.batch.n z.mem
    z ∈ (run P e.ticks s).support ∧ e.ticks ≤ c ∧ z.time ≤ s.time+c ∧
    z.pc = a.pc+3931 ∧ z.halted = false ∧
    rs ∈ a.raw.support ∧ (∀ x ∈ rs, ∀ j, (x j).natAbs.size ≤ b) ∧
    a.D.width rs ≤ b ∧ e.value = a.D.select rs ∧
    z.mem 117 = (rs.length:ℤ) ∧ z.mem 118 = (a.batch.base:ℤ) ∧
    Edge.TableAt z.mem a.batch.base rs.get ∧
    z.mem 41 = (e.value.length:ℤ) ∧ TrimRAM.readRows a.batch.n z.mem = e.value ∧
    Edge.TableAt z.mem (z.mem 218).toNat e.value.get ∧
    z.mem 113 = (cursor z:ℤ) ∧ Guest.Clean (cursor z) z.mem ∧
    cursor z ≤ a.f + g ∧
    ∃ G, a.batch.start ≤ G ∧ G ≤ a.batch.last a.step ∧
      z.mem 218 = (TabAllocate.output G rs.length a.batch.n:ℤ) ∧
      cursor z = G + TabAllocate.capacity rs.length a.batch.n ∧
      a.D.Handoff a.batch.base G rs z.mem := by
  intro z rs
  obtain ⟨done,time⟩ := r.stage.post e he
  have obs : AuxFinish.readPair a.batch.n e ∈
      (a.raw.map (fun xs => (xs,a.D.select xs))).support := by
    rw [← r.pair]
    exact (PMF.mem_support_map_iff ..).mpr ⟨_,he,rfl⟩
  obtain ⟨xs,hx,eq⟩ := (PMF.mem_support_map_iff ..).mp obs
  have mem : rs ∈ a.raw.support := (show xs = rs from congrArg Prod.fst eq) ▸ hx
  obtain ⟨G,lo,hi,out⟩ := done.actual
  refine ⟨r.stage.segment.physical _ he, r.stage.segment.bounded _ he, time, done.pc_eq, done.live,
    mem, sz.roots rs mem, (sz.each rs mem).2, done.ordered, out.controller.stored,
    out.controller.ptr, out.controller.table, done.count, done.read, done.cells, done.free,
    done.clean, r.limit e he, G, lo, hi, out.ptr, ?_, out⟩
  exact Int.ofNat_injective (done.free.symm.trans out.free)

#print axioms AuxWalk.program
#print axioms walk
#print axioms physical
#print axioms Result.ports

end CVPRelease.AuxRate
