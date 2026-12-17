import ExactCVP.ReleaseRiseLoopLoop

/-! # The original-frame interface and the physical law -/
namespace CVPRelease.RiseLoop

open LinftySVP.Algorithm (State Program run)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib
open SpineLaw (Table Width Rows rank read erase confidence)
open RecPlan (fair)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open CVPBase (gsLengthSq)

variable {m n unit : ℕ} {x : Input m n} {P body : Program}
  {entry z : State} {xs : Table} {μ : PMF (Exit Table)}

/-- All ten output registers, including the unmodified pair, local cut and
terminal bit of the original row. The three target words are zero. -/
theorem Output.ports (o : Output x body entry unit xs z) :
    let f := Spine.call (gsLengthSq x.A) 0 x.variance n
    z.mem 205 = (n : ℤ) ∧ z.mem 217 = (x.d : ℤ) ∧ z.mem 218 = 0 ∧
    WordsAt z.mem 170 (SpineRAM.record f x.seed ++ [(n : ℤ),0,0,0]) ∧
    z.mem 173 = ((Projector.step x.A x.variance n).index : ℤ) ∧
    z.mem 174 = ((Projector.step x.A x.variance n).cut.val : ℤ) ∧
    z.mem 176 = (n : ℤ) ∧
    (z.mem 176).toNat - (z.mem 174).toNat = rank x.A x.variance := by
  intro f
  have w := o.current.words
  have r := o.current.loaded
  have idx := r.index
  have cut := r.cut
  have cols := r.cols
  rw [x.first,o.mode.1,o.mode.2.1,o.mode.2.2] at w
  rw [x.first,SpineLaw.initial_step] at idx
  rw [x.first,Spine.Frame.cut,SpineLaw.initial_step] at cut
  rw [x.first] at cols
  refine ⟨r.rank,r.ptr,r.count,w,idx,cut,cols,?_⟩
  rw [cols,cut,Int.toNat_natCast,Int.toNat_natCast]
  rfl

theorem Output.table (o : Output x body entry unit xs z) :
    let l := rank x.A x.variance
    let ys := read l xs
    readRows l z.mem = ys ∧ z.mem 168 = (ys.length : ℤ) ∧
    WordsAt z.mem (base z.mem) (ForestArgs.rowWords ys) ∧
    base z.mem + ys.length*l ≤ free z.mem ∧ Guest.Clean (free z.mem) z.mem := by
  intro l ys
  have b := o.bank.table
  have len : ys.length = xs.length := List.length_map _
  have pair := b.typed o.width
  exact ⟨b.readback o.width,by rw [len,b.count],pair.1,by rw [len]; exact pair.2,o.bank.clean⟩

/-- A composable result for the host. Both stage observations are of the
same stopped run. -/
structure Complete (x : Input m n) (P body : Program) (entry : State) (unit : ℕ)
    (μ : PMF (Exit Table)) : Prop where
  start : Start x entry
  site : At P entry.pc (program body entry.pc)
  path : Paid P entry (cost x body unit entry.pc) (x.dist 0)
    (Traversal x P body entry unit) μ

namespace Complete
variable (h : Complete x P body entry unit μ)
include h

theorem output (e : Exit Table) (he : e ∈ μ.support) :
    Output x body entry unit e.value e.state :=
  (h.path.post e he).1.output h.start

theorem stage : Stage P entry (cost x body unit entry.pc)
    (SpineLaw.finalTable fair x.A x.t (confidence n) (SpineRAM.readBackwards n entry.mem))
    (Output x body entry unit) μ := by
  rw [h.start.readback]
  have a := h.path.stage (out := Output x body entry unit) (fun _ _ _ tr => tr.output h.start)
  rw [Input.dist,List.drop_zero] at a
  exact a

/-- Reading the physical ports of an outcome suffices to recover the typed
recursive call, including the correct number of rows at rank zero. -/
theorem readback :
    μ.map (fun e => readRows (rank x.A x.variance) e.state.mem) =
      RecPlan.build fair n (6 + Regime.logarithm n) x.A x.t x.variance := by
  rw [← h.start.law,← h.path.law,PMF.map_comp,PMF.map,PMF.map]
  exact Flow.bind_on fun e he => congrArg PMF.pure (h.output e he).table.1

theorem typed :
    Stage P entry (cost x body unit entry.pc)
      (RecPlan.build fair n (6 + Regime.logarithm n) x.A x.t x.variance)
      (fun ys z => Output x body entry unit (erase ys) z ∧
        readRows (rank x.A x.variance) z.mem = ys)
      (μ.map fun e => Exit.mk (read (rank x.A x.variance) e.value) e.state e.ticks) := by
  refine ⟨h.path.segment.map _,?_,?_⟩
  · rw [PMF.map_comp,← h.start.law,← h.path.law,PMF.map_comp]
    rfl
  · intro y hy
    obtain ⟨e,he,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    have o := h.output e he
    exact ⟨⟨by change Output x body entry unit (erase (read (rank x.A x.variance) e.value)) e.state
               rw [SpineLaw.erase_read o.width]; exact o,
      o.table.1⟩,(h.path.post e he).2⟩

theorem charged (e : Exit Table) (he : e ∈ μ.support) :
    e.state ∈ (run P e.ticks entry).support ∧
    entry.time + e.ticks ≤ e.state.time ∧
    e.state.time ≤ entry.time + cost x body unit entry.pc ∧
    e.ticks ≤ cost x body unit entry.pc ∧
    cost x body unit entry.pc ≤ budget x body unit entry.pc ∧
    Traversal x P body entry unit e.value e.state e.ticks := by
  have phy := h.path.segment.physical e he
  exact ⟨phy,PublicCopy.live_ticks phy (h.output e he).live,(h.path.post e he).2,
    h.path.segment.bounded e he,cost_le ..,(h.path.post e he).1⟩

theorem resume (N : ℕ) (le : cost x body unit entry.pc ≤ N) :
    run P N entry = μ.bind (fun e => run P (N-e.ticks) e.state) :=
  h.path.segment.resume N le

end Complete

theorem complete (h : Start x entry) (site : At P entry.pc (program body entry.pc))
    (single : Single x P body entry unit) : ∃ μ, Complete x P body entry unit μ := by
  obtain ⟨μ,run⟩ := execute h site single
  exact ⟨μ,h,site,run⟩

#print axioms Output.ports
#print axioms Complete.typed
#print axioms Complete.readback
#print axioms complete
end CVPRelease.RiseLoop
