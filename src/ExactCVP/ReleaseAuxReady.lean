import ExactCVP.ReleaseAuxPublish

/-! # Closing the shared auxiliary reader on the live published memory -/
namespace CVPRelease.AuxPublish
open LinftySVP.Algorithm (Program State Memory)
open Spec (Basis Coeff)
open GramCore (Column Data)
open GramRebase (Represents cache)
open ForestArgs (emitArgs)
open LayerTables (plan Context Finished)
open AuxChart (rank)
open AuxFinish (Problem)
open PickScan (Fraction)
open ForestLoop (Batch)
open RSA.RAM.Lib (WordsAt vw)
open CVP

variable {m n l k i F G f : ℕ} {p : Fraction} {s z v u : State} {P : Program}
  {X : Data m (rank l)} {y : Column m} {D : ℤ}
  {A : Basis m (rank l)} {t : Fin m → ℚ} {Q : ℚ}
  {xs : List (Coeff (rank l-k))} {d : Problem m (rank l)}
  {h : Context (emitArgs n l i F) p G xs.length m k}

def ports (n l i F : ℕ) (p : Fraction) (G N m k : ℕ)
    (h : Context (emitArgs n l i F) p G N m k) : FreshForest.Ports :=
  let a := plan (emitArgs n l i F) p G N m k h
  { LayerTables.ports (emitArgs n l i F) p G N m k h with rows := AuxRows.dst (rank l) a.next }

theorem shared (out : Finished (emitArgs n l i F) X y D k G xs p Q h s v)
    (chart : AuxChart.Done A t h.cut (plan (emitArgs n l i F) p G xs.length m k h).next v u)
    (endp : f = AuxRows.next (rank l) k (plan (emitArgs n l i F) p G xs.length m k h).next)
    (pub : Published d f i u z)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q) (hn : 0 < n) (ne : 0 < xs.length) :
    let x := emitArgs n l i F
    let q := TreeHead.reader A h.cut t Q n i x.j xs ne
    let b := ports n l i F p G xs.length m k h
    FreshForest.Shared false (Batch.fromArgs (emitArgs n l i (f+8))) b q z.mem := by
  intro x q b
  let a := plan x p G xs.length m k h
  let batch := Batch.fromArgs (emitArgs n l i (f+8))
  have top : a.next ≤ f := by rw [endp,AuxRows.next_eq];exact Nat.le_add_right ..
  have space := LayerTables.fit x p G xs.length m k h (q:=q) rfl (le_refl a.next)
  have hi := (show 265 ≤ a.next from h.high.trans
    ((Nat.le_add_right ..).trans a.front_le))
  have copied {ptr : ℕ} {words : List ℤ} (high : 256 < ptr)
      (room : ptr + words.length ≤ a.next) (old : WordsAt v.mem ptr words) :
      WordsAt z.mem ptr words := by
    intro j
    have lt := j.isLt
    exact (pub.kept.old _ (by omega) (by omega)).trans
      ((chart.earlier _ (by omega) (by change _ < a.next;omega)).trans (old j))
  have old (j : ℕ) (lo : 150 ≤ j) (lt : j < 160) (other : j ≠ 155) :
      z.mem j = v.mem j :=
    (pub.kept.stable j lo lt).trans (chart.bank j (by omega) (by omega) other)
  obtain ⟨bank,sums,rows,values,_⟩ := out.reader rep full pos eq ne
  have rowLow : a.next ≤ b.rows := by
    change a.next ≤ AuxRows.dst (rank l) a.next
    unfold AuxRows.dst;omega
  have rowHigh : b.rows ≤ f := by rw [endp];exact Nat.le_add_right ..
  have fits : TreeHead.Fit (FreshForest.args batch b (f+8) 0 0) q :=
    ⟨by change 265 ≤ f+8;omega,space.sumsHigh,space.tableHigh,
      (by decide : 256 < 265).trans_le (hi.trans rowLow),space.qsHigh,
      space.sums.trans (top.trans (Nat.le_add_right ..)),
      space.records.trans (top.trans (Nat.le_add_right ..)),rowHigh.trans (Nat.le_add_right ..),
      space.pairs.trans (top.trans (Nat.le_add_right ..))⟩
  have base : z.mem 155 = (b.rows:ℤ) :=
    (pub.kept.stable _ (by decide) (by decide)).trans chart.chart.base
  have rational : WordsAt z.mem b.rows q.base.leaf.problem.rows := by
      rw [AuxRows.reader_rows q rfl]
      intro j
      have bound : j.val < k*(2+2*rank l) := by
        exact j.isLt.trans_eq ((congrArg List.length (AuxRows.reader_rows q rfl).symm).trans
          q.base.leaf.problem.rows_length)
      have limit : b.rows + k*(2+2*rank l) = f := endp.symm
      exact (pub.kept.old (b.rows+j.val) (by omega) (by omega)).trans (chart.chart.rows j)
  refine ⟨⟨rfl,full,pos,hn⟩,fits,?_,copied space.sumsHigh ?_ sums,
    copied space.tableHigh ?_ rows,copied space.qsHigh ?_ values,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,base,?_,?_,?_⟩
    all_goals rw [old _ (by decide) (by decide) (by decide)]
    exacts [bank.children,bank.sums,bank.table,bank.rank,bank.orig,bank.cut,bank.pairs,bank.stride]
  · unfold LeafPorts.cumulative
    rw [vw,List.length_ofFn]
    exact space.sums
  · rw [PickRow.flat_length];exact space.records
  · exact le_trans (le_of_eq (congrArg (b.qs+·) q.base.leaf.problem.widths_length)) space.pairs
  · exact ⟨le_trans (le_of_eq endp.symm) (Nat.le_add_right ..),rational,.inr (.inl rfl)⟩

#print axioms ports
#print axioms shared
end CVPRelease.AuxPublish
