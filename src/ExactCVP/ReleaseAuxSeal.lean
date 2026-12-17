import ExactCVP.ReleaseAuxEntry
import ExactCVP.ReleaseAuxWalk
import ExactCVP.ReleaseEmitCast

/-! # Construct the actual auxiliary selection problem at an ascending edge -/
namespace CVPRelease.AuxSeal
open AuxEntry (Job Valid Execution plan)
open AuxFinish (Problem)
open LinftySVP.Algorithm (Program State Memory)
open Spec (Basis Coeff)
open RSA.RAM.Lib.Compose (mem_rg)
open SpineLaw (goalSq)

variable {m n k : ℕ} {j : Job m n} {ok : Valid j} {s a z v u : State} {P : Program}

theorem anchor (e : Execution ok P s v k) : v.mem 159 = s.mem 159 := by
  obtain ⟨_,r⟩ := e.paid
  apply r.frame
  have high := ok.layout.front
  have top := j.extent
  rw [AuxEntry.writes,Finset.mem_union,not_or,Finset.mem_union,not_or]
  refine ⟨?_,?_,?_⟩
  · change 159 ∉ LayerCache.region j.free j.afterCache
    rw [LayerCache.mem_region];omega
  · rw [AuxEntry.installWrites,mem_rg];omega
  · change 159 ∉ ((LayerScale.writes ∪ Transfers.touched LayerScale.load) ∪
      WeightFrame.writes j.afterCache m j.rank j.cur.cut j.rows.length) ∪
      (Transfers.touched LayerTables.wire ∪ ChartPack.writes (plan ok))
    simp only [Finset.mem_union,not_or]
    exact ⟨⟨⟨by rw [LayerScale.mem_writes];omega,by decide⟩,
      by rw [WeightFrame.mem_writes];omega⟩,by decide, ChartPack.reserved (by decide)
        (by decide) (by decide) (by decide) (by decide)⟩

def problem (ok : Valid j) : Problem m j.rank where
  matrix := LayerCache.matrix j.free m n
  target := LayerCache.target j.free m n j.cur.start
  c := ⟨n,j.den,j.margin.num,j.margin.den⟩
  X := GramRebase.matrix j.cols
  y := j.rhs
  A := j.basis
  t := j.point
  qSq := goalSq j.parent
  rep := by
    have h := ok.projected.1
    obtain ⟨rep,_⟩ := SpineRise.target_spec ok.prev.positive ok.previous n j.parent.result.index
    refine ⟨h.pos,fun i r => ?_,fun i => ?_,rep.den,rep.exactValue.symm⟩
    · exact (GramInteger.cast_apply _ i).trans (congrFun (h.point r) i)
    · exact (GramInteger.cast_apply _ i).trans (congrFun h.vector i)

def next (ok : Valid j) := AuxRows.next j.rank j.cur.cut (plan ok).next

theorem earlier (ok : Valid j) :
    j.afterCache ≤ (plan ok).next ∧ (plan ok).next ≤ next ok := by
  obtain ⟨_,_,front,le⟩ := AuxEntry.order ok
  rw [next,AuxRows.next_eq]
  exact ⟨front.trans le,Nat.le_add_right ..⟩

theorem before (e : Execution ok P s v k) :
    (problem ok).Sources (plan ok).next v.mem := by
  have high := ok.layout.front
  obtain ⟨a,b,c,_,_⟩ := LayerCache.order j.free m n j.cur.start
  have mat := e.handoff.meaning.scores.castMatrix
  rw [e.handoff.resident.ports.mat,Int.toNat_natCast] at mat
  exact ⟨high.trans a,high.trans (a.trans b),by
    change LayerCache.matrix j.free m n + m*j.rank ≤ _
    rw [← j.rank_eq]
    exact c.trans (j.score_end.trans (earlier ok).1),
    j.score_end.trans (earlier ok).1,mat,e.handoff.resident.views.vec⟩

theorem publish (e : Execution ok P s v k)
    (chart : AuxChart.Done j.basis j.point j.cut_le (plan ok).next v u) :
    AuxPublish.Args (problem ok) (next ok) j.cur.result.index u.mem := by
  have pre := (before e).keep (v:=u.mem) (fun i lo hi => chart.earlier _ lo hi)
  have hi := (earlier ok).2
  have low := e.handoff.sources
  have port := e.handoff.resident.ports
  have recd := e.handoff.record
  have b : v.mem 177 = j.margin.num := congrArg PickScan.Fraction.num recd.margin
  have q : v.mem 178 = j.margin.den := congrArg PickScan.Fraction.den recd.margin
  have cols : v.mem 176 = (j.rank:ℤ) := recd.cols.trans (congrArg Nat.cast j.rank_eq)
  refine ⟨⟨pre.matrixHigh,pre.targetHigh,pre.matrixEnd.trans hi,pre.targetEnd.trans hi,
    pre.matrix,pre.target⟩,chart.clean,chart.chart.free,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [chart.bank _ (by decide) (by decide) (by decide)]
  exacts [low.dim,cols,port.mat,port.vec,low.rank,port.den,b,q,recd.index]

#print axioms anchor
#print axioms earlier
#print axioms before
#print axioms publish
end CVPRelease.AuxSeal
