import ExactCVP.ReleaseLayerTables
import ExactCVP.ReleaseForestSwitch

/-! # The actual arrays exported to the next forest -/
namespace CVPRelease.LayerTables
open LinftySVP.Algorithm (Program State Memory)
open ForestArgs (Args Shape)
open ForestLoop (Batch)
open GramCore (Data Column)
open GramRebase (cache Represents)
open Spec (Basis Coeff)
open PickScan (Fraction)
open FlagImage (Local)
open WeightFrame (frontier records sumBase)
open RSA.RAM.Lib (WordsAt vw)
open scoped RSA.Machine.Primitives
open CVP

variable {m k G : ℕ} {x : Args} {p : Fraction} {Q : ℚ} {P : Program}
    {s v u z : State} {X : Data m (15*x.d+x.tail)} {y : Column m} {D : ℤ}
    {xs : List (Coeff (15*x.d+x.tail-k))}
    {A : Basis m (15*x.d+x.tail)} {t : Fin m → ℚ}
    {h : Context x p G xs.length m k}

def reposition (x : Args) (f : ℕ) : Args := {x with f := f}

def ports (x : Args) (p : Fraction) (G N m k : ℕ) (h : Context x p G N m k) :
    FreshForest.Ports :=
  let a := plan x p G N m k h
  ⟨sumBase x.f m (15*x.d+x.tail) k N, records x.f m (15*x.d+x.tail) k N, a.F, a.pairs⟩

theorem earlier (f m l k N : ℕ) : f ≤ records f m l k N := by
  unfold records
  split
  · exact le_rfl
  · unfold WeightJoin.rowBase WeightJoin.targetBase WindowTable.base
    omega

theorem fit (x : Args) (p : Fraction) (G N m k : ℕ) (h : Context x p G N m k)
    {q : EndLeaf.Request x.d x.tail m k} (size : q.xs.length = N)
    {f : ℕ} (room : (plan x p G N m k h).next ≤ f) :
    let b := ports x p G N m k h
    let batch := Batch.fromArgs (reposition x f)
    TreeHead.Fit (FreshForest.args batch b f 0 0) q := by
  intro b batch
  let l := 15*x.d+x.tail
  let a := plan x p G N m k h
  have lo : 265 ≤ b.table := h.high.trans (earlier ..)
  have eq : b.sums + N = b.rows ∧ b.table + N*(l-k) + 4*N = b.sums :=
    (WeightFrame.capacity x.f m l k N).2.2
  have eq₁ : b.qs = b.rows + k*l + k + k := rfl
  have eq₂ : b.qs+2*k ≤ f := room
  change TreeHead.Fit (FreshForest.args batch b f 0 0) q
  constructor
  · change 265 ≤ f;omega
  · change 256 < b.sums;omega
  · change 256 < b.table;omega
  · change 256 < b.rows;omega
  · change 256 < b.qs;omega
  · change b.sums+q.xs.length ≤ f;omega
  · change b.table+q.xs.length*(l-k) ≤ f;rw [size];omega
  · change b.rows ≤ f;omega
  · exact eq₂

theorem Finished.keep (out : Finished x X y D k G xs p Q h s z) :
    (∀ i, (140 ≤ i ∧ i < 150) ∨ (160 ≤ i ∧ i < 200) → z.mem i = s.mem i) ∧
    (∀ i, 256 < i → i < x.f → z.mem i = s.mem i) ∧ z.mem 150 = (xs.length:ℤ) := by
  obtain ⟨v,stored,keep,prior⟩ := out.source
  refine ⟨?_,?_,(keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    stored.result.ports.count⟩
  · exact fun i hi => (keep i (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (stored.bank i hi)
  · exact fun i lo hi => (prior _ lo (hi.trans_le (Nat.le_add_right ..))).trans (stored.earlier i lo hi)

theorem Finished.reader (out : Finished x X y D k G xs p Q h s z)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q) (ne : 0 < xs.length) :
    let q := TreeHead.reader A h.cut t Q x.n x.i x.j xs ne
    let a := plan x p G xs.length m k h
    let b := ports x p G xs.length m k h
    TreeHead.Durable (FreshForest.args (Batch.fromArgs x) b a.next 0 0) q z.mem ∧
    WordsAt z.mem b.sums (LeafPorts.cumulative q) ∧
    WordsAt z.mem b.table (xs.flatMap vw) ∧
    WordsAt z.mem b.qs q.base.leaf.problem.widths ∧
    ChartPack.Compatible a D X y q := by
  intro q a b
  obtain ⟨v,stored,keep,prior⟩ := out.source
  have matchQ : a.Q = q.base.variance := (SpineRise.target_spec pos eq x.n x.i).1.exactValue
  have link : ChartPack.Compatible a D X y q := ⟨rep,full,rfl,rfl,matchQ⟩
  have data := out.chart.shared.request link
  have reading := WeightFrame.Result.reader (q:=q) stored.result rep full pos rfl
  have same (i : ℕ) (ok : i = 150 ∨ i = 151 ∨ i = 152 ∨ i = 153 ∨ i = 154 ∨ i = 156) :=
    keep i (by omega) (by omega) (by omega) (by omega) (by omega)
  have sums := (same 151 (by decide)).trans stored.result.ports.cumulative
  have rows := (same 152 (by decide)).trans stored.result.ports.table
  have high := h.high
  have range (i : ℕ) (lo : x.f ≤ i) (hi : i < (v.mem 113).toNat) : z.mem i = v.mem i := by
    rw [stored.result.ports.free,Int.toNat_natCast] at hi
    exact prior i (by omega) hi
  obtain ⟨_,arr,table⟩ := reading.reuse (same 151 (by decide)) (same 152 (by decide)) range 0 0 0 0
  rw [sums,Int.toNat_natCast] at arr
  rw [rows,Int.toNat_natCast] at table
  refine ⟨⟨out.keep.2.2,sums,rows,?_,?_,out.chart.base,?_,out.chart.ptr,
    data.2.2.2.2.1⟩,arr,table,data.2.2.1,link⟩
  · exact (same 153 (by decide)).trans stored.result.ports.rank
  · exact (same 154 (by decide)).trans stored.result.ports.original
  · exact (same 156 (by decide)).trans stored.result.ports.cut

#print axioms ports
#print axioms fit
#print axioms Finished.keep
#print axioms Finished.reader
end CVPRelease.LayerTables
