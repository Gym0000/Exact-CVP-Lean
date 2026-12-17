import ExactCVP.ReleaseLayerPriceSegment

/-! # Entering the weighted prefix over arbitrary destination words -/

namespace CVPRelease.LayerPrice

open LinftySVP.Algorithm (Program State Memory bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open ForestArgs (Args)
open GramCore (Data Column)
open GramRebase (Represents)
open Spec (Basis Coeff)
open PickScan (Fraction)
open LayerScale (Value load band)
open scoped RSA.Machine.Primitives

variable {m l k g ch : ℕ} {x : Args} {X : Data m l} {y : Column m} {D : ℤ}
    {A : Basis m l} {t : Fin m → ℚ} {p : Fraction} {xs : List (Coeff (l-k))}
    {s v : State} {Q : ℚ}

/-- The entry data of Feed with no restriction on the old tail. -/
structure Resident (x : Args) (X : Data m l) (y : Column m) (D : ℤ)
    (g ch k : ℕ) (xs : List (Coeff (l-k))) (p : Fraction) (s : State) : Prop where
  valid : x.Valid
  rank : x.l = l
  cut : k ≤ l
  input : ForestArgs.Input x s.mem
  num : s.mem 171 = p.num
  den : s.mem 172 = p.den
  ambient : s.mem 160 = (m:ℤ)
  cols : s.mem 180 = (g:ℤ)
  atCut : s.mem 174 = (k:ℤ)
  count : s.mem 168 = (xs.length:ℤ)
  scale : s.mem 181 = D
  base : s.mem 167 = (ch:ℤ)
  layout : WindowTable.Layout g ch x.f m l k xs.length
  packed : GramRAM.Packed s.mem g X y
  child : Edge.TableAt s.mem ch xs.get
  live : s.halted = false

theorem resident (h : LayerScale.Feed x X y D g ch k xs p s) :
    Resident x X y D g ch k xs p s :=
  ⟨h.valid,h.rank,h.cut,h.input,h.num,h.den,h.ambient,h.cols,h.atCut,h.count,h.scale,
    h.base,h.layout,h.packed,h.child,h.live⟩

namespace Resident

variable (h : Resident x X y D g ch k xs p s)
include h

theorem scaled :
    ∃ z, Segment LayerScale.text s z LayerScale.writes (LayerScale.price x p s.pc) ∧
      ForestArgs.Shape x z.mem ∧ Value x p z.mem := by
  obtain ⟨u,r,_,fr,wr⟩ := LayerScale.exact_run h.valid h.input h.num h.den
  have path : Path LayerScale.text s.mem LayerScale.writes := ⟨_,u,_,r,fr,wr⟩
  have spec : Contract s (LayerScale.program s.pc) 47 (LayerScale.price x p s.pc)
      (fun z => ForestArgs.Shape x z.mem ∧ Value x p z.mem) := by
    intro P site
    obtain ⟨z,call,pc,shape,value,_⟩ := LayerScale.placed h.valid h.input h.num h.den h.live site
    exact ⟨z,call,pc,shape,value⟩
  obtain ⟨W,z,j,ret,out,_,time⟩ := path.matching h.live rfl rfl spec
  exact ⟨z,⟨⟨W,j,ret⟩,time⟩,out⟩

theorem preload (keep : ∀ i, 140 ≤ i → i < 200 → v.mem i = s.mem i) :
    Transfers.bounded load (band x m k g ch xs.length D) v.mem := by
  simp only [Transfers.bounded,load,List.forall_mem_cons,List.not_mem_nil,
    IsEmpty.forall_iff,implies_true,and_true]
  change bits (v.mem 160) ≤ _ ∧ bits (v.mem 146) ≤ _ ∧ bits (v.mem 180) ≤ _ ∧
    bits (v.mem 141) ≤ _ ∧ bits (v.mem 174) ≤ _ ∧ bits (v.mem 168) ≤ _ ∧
    bits (v.mem 181) ≤ _ ∧ bits (v.mem 167) ≤ _ ∧ bits (v.mem 140) ≤ _
  repeat' rw [keep _ (by decide) (by decide)]
  simp only [Setup.bits_nat,h.ambient,h.input.pointer,h.cols,h.input.current,
    h.atCut,h.count,h.scale,h.base,h.input.rank,band]
  repeat' apply And.intro
  all_goals omega

theorem ready :
    ∃ z, Segment initial s z initialWrites (LayerScale.charge x p m k g ch xs.length D s.pc) ∧
      ForestArgs.Shape x z.mem ∧ Value x p z.mem ∧
      WindowTable.Input g ch x.f X y D k xs x.n z.mem := by
  obtain ⟨v,first,shape,val⟩ := h.scaled
  have mid (i : ℕ) (lo : 140 ≤ i) (hi : i < 200) : v.mem i = s.mem i :=
    first.frame _ (by rw [LayerScale.mem_writes];omega)
  have valid : Transfers.valid load := by
    simp [load,Transfers.valid,Transfers.dest,Transfers.src,List.nodup_cons]
  obtain ⟨z,second,cp⟩ := Segment.copy valid (h.preload mid) first.live
  have low (i : ℕ) (hi : i < 200) (other : i ≠ 20) : z.mem i = v.mem i :=
    second.frame _ (by simp [Transfers.touched,Transfers.writes,Transfers.dest,load];omega)
  have high (i : ℕ) (hi : 256 < i) : z.mem i = s.mem i :=
    (first.join second).frame _ (by
      rw [Finset.mem_union,LayerScale.mem_writes]
      simp [Transfers.touched,Transfers.writes,Transfers.dest,load];omega)
  have copied (i : ℕ) (lo : 140 ≤ i) (hi : i < 200) : Transfers.read v.mem i = s.mem i := by
    rw [Transfers.read,ite_eq_right (by omega)]
    exact mid _ lo hi
  have rank := h.input.current.trans (congrArg Nat.cast h.rank)
  have packed : GramRAM.Packed z.mem g X y := by
    have := h.layout.colsHigh
    exact fun i hi j => (high _ (by omega)).trans (h.packed i hi j)
  have table : Edge.TableAt z.mem ch xs.get := by
    have := h.layout.childHigh
    exact fun i j => (high _ (by omega)).trans (h.child i j)
  refine ⟨z,first.join second,?_,
    ⟨(low _ (by decide) (by decide)).trans val.1,(low _ (by decide) (by decide)).trans val.2⟩,
    ⟨⟨?_,?_,?_,?_,packed⟩,?_⟩,?_,?_,?_,?_,table⟩
  · cases shape
    constructor <;> rw [low _ (by decide) (by decide)] <;> assumption
  · exact (cp (r[210],r[160]) (by decide)).trans ((copied 160 (by decide) (by decide)).trans h.ambient)
  · exact (cp (r[211],r[146]) (by decide)).trans ((copied 146 (by decide) (by decide)).trans h.input.pointer)
  · exact (cp (r[212],r[180]) (by decide)).trans ((copied 180 (by decide) (by decide)).trans h.cols)
  · exact (cp (r[216],r[141]) (by decide)).trans ((copied 141 (by decide) (by decide)).trans rank)
  · exact (cp (r[217],r[174]) (by decide)).trans ((copied 174 (by decide) (by decide)).trans h.atCut)
  · exact (cp (r[243],r[181]) (by decide)).trans ((copied 181 (by decide) (by decide)).trans h.scale)
  · exact (cp (r[244],r[167]) (by decide)).trans ((copied 167 (by decide) (by decide)).trans h.base)
  · exact (cp (r[233],r[168]) (by decide)).trans ((copied 168 (by decide) (by decide)).trans h.count)
  · exact (cp (r[245],r[140]) (by decide)).trans ((copied 140 (by decide) (by decide)).trans h.input.rank)

theorem weighted (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q) :
    ∃ z, Segment buildWeights s z (weightWrites x.f m l k xs.length)
        (LayerWeight.cost x X y D g ch k xs p s.pc) ∧
      ForestArgs.Shape x z.mem ∧ Value x p z.mem ∧
      WeightFrame.Result x.f X y D k xs (Pick.qSq Q x.n x.i) x.n z.mem := by
  obtain ⟨v,pre,shape,val,input⟩ := h.ready
  obtain ⟨scale,positive,raw⟩ := LayerWeight.level val pos eq
  obtain ⟨z,j,_,all⟩ := WeightFrame.placed h.layout input rep full h.cut (fun _ => positive) pre.live
  have run := all _ (EndLeaf.Boundary.host_at v.pc WeightFrame.text [])
  have second : Segment WeightFrame.text v z (WeightFrame.writes x.f m l k xs.length)
      (WeightFrame.fee x.f X y D k xs x.n v) :=
    ⟨⟨_,j,run.paid.toReturn⟩,run.paid.cost⟩
  have pc : v.pc = s.pc + 57 := pre.pc
  rw [WeightFrame.fee,raw,pc] at second
  have old (i : ℕ) (lo : 100 ≤ i) (hi : i ≤ 118) (ne : i ≠ 113) : z.mem i = v.mem i := by
    have := run.high
    exact run.paid.frame i (by rw [WeightFrame.mem_writes];omega)
  refine ⟨z,pre.join second,?_,⟨run.frame.raw.1.trans val.1,run.frame.raw.2.trans val.2⟩,
    scale ▸ run.result⟩
  cases shape
  constructor <;> rw [old _ (by decide) (by decide) (by decide)] <;> assumption

end Resident
#print axioms Resident.ready
#print axioms Resident.weighted
end CVPRelease.LayerPrice
