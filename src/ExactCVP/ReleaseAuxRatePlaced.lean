import ExactCVP.ReleaseAuxRatePublish

/-! # Physical bounds from the end of LayerTables through selection -/

namespace CVPRelease.AuxRate

open LinftySVP.Algorithm (State Program run)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVPRelease.Flow (Exit)

variable {a : Frame} {w : Layer a} {v u z : State} {P : Program} {b k : ℕ}

/-- The very same return state is used in the fixed text judgment and
as the stochastic dispatch entry. -/
structure Prepared (w : Layer a) (P : Program) (v u z : State) (k : ℕ) : Prop where
  entry : Entry w v
  placed : Guest.Placed P v.pc (ScheduleRAM.code prefixText v.pc)
  path : Path prefixText P v z (writes a) k (a.chart+a.publish)
  rows : Converted a v u
  published : AuxPublish.Published a.D a.next a.i u z
  start : Start a w.ports z
  site : Guest.Placed P z.pc (AuxWalk.program z.pc)

theorem prepare (e : Entry w v) (site : Guest.Placed P a.pc (program a.pc)) :
    ∃ u z k, Prepared w P v u z k := by
  have loc := site
  rw [text_eq,← e.pc] at loc
  unfold program at site
  obtain ⟨u,j,r,pc,c⟩ := chart_path e (Compile.placed_left site)
  have more := Compile.placed_right site
  rw [AuxChart.length] at more
  have put := Compile.placed_left more
  rw [← pc] at put
  obtain ⟨z,mv,after,pub⟩ := publish_path (e.desc.after c) r.live put
  rw [pc,e.count c] at mv
  have endpc : z.pc = a.pc+271 := by rw [after,pc]
  have rest := Compile.placed_right more
  rw [AuxPublish.length] at rest
  refine ⟨u,z,j+48,e,Compile.placed_left loc,r.join mv,c,pub,e.start c pub mv.live endpc,?_⟩
  rw [endpc]
  exact rest

theorem Prepared.library (q : Prepared w P v u z k) :
    (∃ W, Runs W prefixText v.mem k (writes a) (fun m => m = z.mem)) ∧
    PrefixIn prefixText v.mem k (writes a) ∧ SameOutside (writes a) v.mem z.mem ∧
    WritePrefix P v k (writes a) ∧ DenomRAM.Billed P v z k ∧
    ∀ j ≤ k, ∀ y ∈ (run P j v).support, SameOutside (writes a) v.mem y.mem :=
  q.path.library q.entry.live q.placed prefix_clean

/-- The stochastic execution uses AuxWalk.execute and retains its
readback law after prepending the deterministic stages. -/
theorem Prepared.execute (q : Prepared w P v u z k) :
    ∃ μ, Result a P v z.mem (a.forest w.ports P.length + a.charge) a.growth μ := by
  obtain ⟨μ,suffix⟩ := walk q.start q.site
  obtain ⟨ν,r⟩ := suffix.before q.path.localRun
  rw [← a.split]
  exact ⟨ν,r⟩

theorem execute (sz : Sizes a b) (e : Entry w v) (site : Guest.Placed P a.pc (program a.pc)) :
    Estimate a b ∧ ∃ u z k μ, Prepared w P v u z k ∧
      Result a P v z.mem (a.forest w.ports P.length + (a.batch.slots+1)*Unit b)
        ((a.batch.slots+1)*Extra b + a.batch.count*a.step) μ := by
  obtain ⟨u,z,k,q⟩ := prepare e site
  obtain ⟨μ,h⟩ := q.execute
  have est := estimate sz
  exact ⟨est,u,z,k,μ,q,h.mono (Nat.add_le_add_left est.charge _) est.growth⟩

/-- Old high words below the incoming cursor and the newly built rational
chart remain available at the selected exit, as do the eight saved fields. -/
theorem Prepared.preserved (q : Prepared w P v u z k) {c g : ℕ} {μ : Returns a}
    (r : Result a P v z.mem c g μ) (y : Exit (List a.batch.Row)) (hy : y ∈ μ.support) :
    (∀ j, 256 < j → j < a.f → y.state.mem j = v.mem j) ∧
    y.state.mem 150 = (a.xs.length:ℤ) ∧
    y.state.mem 155 = (AuxRows.dst (AuxChart.rank a.l) a.f:ℤ) ∧
    a.D.Saved a.next y.state.mem ∧
    WordsAt y.state.mem (AuxRows.dst (AuxChart.rank a.l) a.f)
      (AuxRows.rationalRows a.A a.t a.hk) := by
  have out := (r.stage.post y hy).1
  have down : a.next ≤ a.batch.base := Nat.le_add_right ..
  have held := q.published.kept.trans out.kept down
  have top : a.f ≤ a.next := by rw [Frame.next,AuxRows.next_eq]; exact Nat.le_add_right ..
  have saved : a.D.Saved a.next y.state.mem := by
    have eq : a.batch.base-8 = a.next := Nat.add_sub_cancel ..
    rw [← eq]
    exact out.saved
  refine ⟨fun j lo hi => (held.old j lo (hi.trans_le top)).trans (q.rows.earlier j lo hi),
    (out.kept.stable _ (by decide) (by decide)).trans q.start.count,
    (held.stable _ (by decide) (by decide)).trans q.rows.chart.base, saved, ?_⟩
  intro j
  have hi : 265 ≤ a.f := q.entry.desc.sources.high
  have low : a.f ≤ AuxRows.dst (AuxChart.rank a.l) a.f := by unfold AuxRows.dst; omega
  have lt : j.val < a.k*(2+2*AuxChart.rank a.l) := by
    let label := AuxRows.label a.A a.t a.hk 0
    exact j.isLt.trans_eq ((congrArg List.length (AuxRows.reader_rows label rfl).symm).trans
      label.base.leaf.problem.rows_length)
  exact (held.old _ (by omega) (Nat.add_lt_add_left lt _)).trans (q.rows.chart.rows j)

#print axioms Prepared.library
#print axioms Prepared.execute
#print axioms Prepared.preserved
#print axioms execute

end CVPRelease.AuxRate
