import ExactCVP.ReleaseAuxSeal

/-! # Reindex the actual child table and call the unshifted reader -/
namespace CVPRelease.AuxSeal
open AuxEntry (Job Valid Execution plan)
open AuxFinish (Problem)
open LinftySVP.Algorithm (Program State Memory)
open Spec (Basis Coeff)
open SpineLaw (goalSq reindex Rows)
open ForestArgs (emitArgs)
open AuxChart (rank)
open ForestLoop (Batch)
open GramCore (Data Column)
open PickScan (Fraction)
open CVP

variable {m n l k i F G f : ℕ} {p : Fraction} {s a z v u : State} {P : Program}

theorem link {X : Data m (rank l)} {y : Column m} {D : ℤ}
    {A : Basis m (rank l)} {t : Fin m → ℚ} {Q : ℚ}
    {xs : Rows (rank l-k)} {d : Problem m (rank l)}
    {h : LayerTables.Context (emitArgs n l i F) p G xs.length m k}
    (out : LayerTables.Finished (emitArgs n l i F) X y D k G xs p Q h a v)
    (chart : AuxChart.Done A t h.cut (LayerTables.plan (emitArgs n l i F) p G xs.length m k h).next v u)
    (endp : f = AuxRows.next (rank l) k (LayerTables.plan (emitArgs n l i F) p G xs.length m k h).next)
    (pub : AuxPublish.Published d f i u z)
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q) (hn : 0 < n)
    (idx : i = (Projector.step A Q n).index) (hk : (Projector.step A Q n).cut.val = k)
    (ys : Rows (rank l-(Projector.step A Q n).cut.val))
    (cast : ys = reindex (congrArg (rank l-·) hk) xs) (ne : 0 < ys.length) :
    let x := emitArgs n l i (f+8)
    let b := AuxPublish.ports n l i F p G xs.length m k h
    FreshForest.Shared false (Batch.fromArgs x) b (FreshForest.reader x A t Q ys ne) z.mem := by
  subst k
  rw [SpineLaw.reindex_self] at cast
  subst ys
  intro x b
  have same := AuxPublish.shared out chart endp pub rep full pos eq hn ne
  have depth : (emitArgs n l i F).j = Forest.depth A Q n := by
    change 24 * Regime.logarithm n * i - 1 = _
    rw [idx];rfl
  change FreshForest.Shared false (Batch.fromArgs x) b
    (TreeHead.reader A h.cut t Q n i (emitArgs n l i F).j xs ne) z.mem at same
  have compat : TreeHead.reader A h.cut t Q n i (emitArgs n l i F).j xs ne =
      FreshForest.reader x A t Q xs ne := by
    rw [depth]
    exact congrArg (fun ix => TreeHead.reader A h.cut t Q n ix (Forest.depth A Q n) xs ne) idx
  exact Eq.mp (congrArg (fun req => FreshForest.Shared false (Batch.fromArgs x) b req z.mem) compat) same

variable {j : Job m n} {ok : Valid j}
def child (ok : Valid j) :
    Rows (j.rank-(Projector.step j.basis j.cur.variance n).cut.val) :=
  reindex ((congrArg (j.rank-·) ok.step.2.1).trans j.residual) j.xs

def args (ok : Valid j) := emitArgs n j.cur.cols j.cur.result.index (next ok + 8)
def ports (ok : Valid j) := AuxPublish.ports n j.cur.cols j.cur.result.index
  j.afterCache j.raw j.cacheBase j.rows.length m j.cur.cut ok.context

theorem child_eq (ok : Valid j) : child ok =
    reindex (congrArg (j.rank-·) ok.step.2.1) j.rows := (SpineLaw.reindex_trans ..).symm

theorem child_cast (ok : Valid j) : child ok =
    EmitCast.childRows (Projector.image j.A j.cur.start) j.cur.variance n
      (reindex (SpineLaw.child_rank ok.ctx) j.xs) := (SpineLaw.reindex_trans ..).symm

theorem ready (e : Execution ok P s v k)
    (chart : AuxChart.Done j.basis j.point j.cut_le (plan ok).next v u)
    (pub : AuxPublish.Published (problem ok) (next ok) j.cur.result.index u z) :
    ForestArgs.Input (args ok) z.mem ∧ z.mem 150 = ((child ok).length:ℤ) ∧
      ∀ ne : 0 < (child ok).length, FreshForest.Shared false (Batch.fromArgs (args ok))
        (ports ok) (FreshForest.reader (args ok) j.basis j.point j.cur.variance (child ok) ne)
        z.mem := by
  obtain ⟨a,_,out⟩ := e.finished
  have count : (child ok).length = j.rows.length := by
    rw [child_eq, reindex,List.length_map]
  refine ⟨?_,?_,fun ne => link out chart rfl pub ok.projected.1 ok.projected.2
    ok.ctx.positive ok.value ok.positive ok.step.1.symm ok.step.2.1 _ (child_eq ok) ne⟩
  · have ports := pub.input
    change ForestArgs.Input (emitArgs n j.rank j.cur.result.index (next ok+8)) z.mem at ports
    rw [← j.rank_eq] at ports
    exact ports
  · rw [count,pub.kept.stable _ (by decide) (by decide),
      chart.bank _ (by decide) (by decide) (by decide)]
    exact out.keep.2.2

theorem law (ok : Valid j) :
    let p := AuxWalk.raw (args ok) j.basis j.point j.cur.variance (child ok)
    (p.map (problem ok).select).map EmitCast.lowerRows =
      SpineLaw.recorded RecPlan.fair j.A j.t (SpineLaw.confidence n)
        j.parent j.cur (SpineLaw.erase j.xs) := by
  intro p
  refine (PMF.map_comp (problem ok).select (show PMF (Rows j.rank) from p) EmitCast.lowerRows).trans ?_
  refine Eq.trans ?_ (SpineLaw.recorded_typed RecPlan.fair ok.ctx j.t
    (SpineLaw.confidence n) j.parent j.xs).symm
  refine Eq.trans (congrArg (fun cs => (Forest.forest j.basis j.point j.cur.variance RecPlan.fair n
    j.cur.cols (args ok).reps cs).map (EmitCast.lowerRows ∘ (problem ok).select)) (child_cast ok)) ?_
  exact EmitCast.forest_emit (Projector.image j.A j.cur.start) j.point j.cur.variance
    (goalSq j.parent) n (reindex (SpineLaw.child_rank ok.ctx) j.xs) (SpineLaw.confidence n)

#print axioms link
#print axioms child_eq
#print axioms child_cast
#print axioms ready
#print axioms law
end CVPRelease.AuxSeal
