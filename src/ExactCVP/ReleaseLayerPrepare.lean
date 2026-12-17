import ExactCVP.ReleaseLayerScale

/-! # Feeding the weight constructor from a live ascending frame -/
namespace CVPRelease.LayerScale
open LinftySVP.Algorithm (Memory State Program bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open Edge (ExactRun TableAt)
open ForestArgs (Args Shape Input)
open GramCore (Data Column)
open PickScan (Fraction)
open Spec (Coeff Basis)
open FlagImage (Local)
open scoped RSA.Machine.Primitives

def load : List Transfers.Link :=
  [(r[210],r[160]),(r[211],r[146]),(r[212],r[180]),(r[216],r[141]),
   (r[217],r[174]),(r[233],r[168]),(r[243],r[181]),(r[244],r[167]),(r[245],r[140])]

def pre (pc : ℕ) := program pc ++ Transfers.program load (pc+47)
theorem pre_length (pc : ℕ) : (pre pc).length = 57 := by
  rw [pre,List.length_append,length,Transfers.length];rfl

def band (x : Args) (m k g ch n : ℕ) (D : ℤ) :=
  m.size+x.f.size+g.size+x.l.size+k.size+n.size+bits D+ch.size+x.n.size

variable {m l : ℕ}

structure Feed (x : Args) (X : Data m l) (y : Column m) (D : ℤ)
    (g ch k : ℕ) (xs : List (Coeff (l-k))) (p : Fraction) (s : State) : Prop where
  valid : x.Valid
  rank : x.l = l
  cut : k ≤ l
  input : Input x s.mem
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
  child : TableAt s.mem ch xs.get
  clean : Guest.Clean x.f s.mem
  live : s.halted = false

structure Prepared (x : Args) (X : Data m l) (y : Column m) (D : ℤ)
    (g ch k : ℕ) (xs : List (Coeff (l-k))) (p : Fraction) (s v : State) : Prop where
  frame : ∀ i, (140 ≤ i ∧ i < 200) ∨ 257 ≤ i → v.mem i = s.mem i
  clean : Guest.Clean x.f v.mem
  value : Value x p v.mem
  header : Shape x v.mem
  weight : WindowTable.Input g ch x.f X y D k xs x.n v.mem

variable {x : Args} {p : Fraction} {s z v : State} {P : Program} {i k g ch : ℕ}
    {X : Data m l} {y : Column m} {D : ℤ} {xs : List (Coeff (l-k))}

theorem placed (valid : x.Valid) (h : Input x s.mem) (num : s.mem 171 = p.num)
    (den : s.mem 172 = p.den) (live : s.halted = false)
    (here : Guest.Placed P s.pc (program s.pc)) :
    ∃ v, Local P s v (price x p s.pc) ∧ v.pc = s.pc+47 ∧ Shape x v.mem ∧ Value x p v.mem ∧
      SameOutside writes s.mem v.mem := by
  obtain ⟨o,e,out,fr,wr⟩ := exact_run valid h num den
  have path : ExactRun (window x p) text s.mem o (ticks x) writes := ⟨e,fr,wr⟩
  obtain ⟨v,pc,on,eq,span,time,_⟩ := path.placed (post:=fun u => u = o)
    rfl P s rfl live here _ le_rfl
  have mem : v ∈ (LinftySVP.Algorithm.run P (ticks x) s).support := by rw [span.run];simp
  rw [← eq] at out fr
  exact ⟨v,⟨⟨_,Nat.le_of_add_le_add_left ((PublicCopy.live_ticks mem on).trans time),
    span.run⟩,time,on⟩,pc,out.1,out.2,fr⟩

theorem preload (h : Feed x X y D g ch k xs p s) (fr : SameOutside writes s.mem v.mem) :
    Transfers.bounded load (band x m k g ch xs.length D) v.mem := by
  have keep (i : ℕ) (lo : 140 ≤ i) (hi : i < 200) := fr i (by rw [mem_writes];omega)
  simp only [Transfers.bounded, load,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  change bits (v.mem 160) ≤ _ ∧ bits (v.mem 146) ≤ _ ∧ bits (v.mem 180) ≤ _ ∧
    bits (v.mem 141) ≤ _ ∧ bits (v.mem 174) ≤ _ ∧ bits (v.mem 168) ≤ _ ∧
    bits (v.mem 181) ≤ _ ∧ bits (v.mem 167) ≤ _ ∧ bits (v.mem 140) ≤ _
  repeat' first | rw [keep _ (by decide) (by decide)]
  have cast (n : ℕ) : bits (n:ℤ) = n.size := rfl
  simp only [cast,h.ambient,h.input.pointer,h.cols,h.input.current,
    h.atCut,h.count,h.scale,h.base,h.input.rank,band]
  repeat' apply And.intro
  all_goals omega

def charge (x : Args) (p : Fraction) (m k g ch u : ℕ) (D : ℤ) (pc : ℕ) :=
  price x p pc + Transfers.price load (band x m k g ch u D)

theorem prepare (h : Feed x X y D g ch k xs p s) (site : Guest.Placed P s.pc (pre s.pc)) :
    ∃ z, Local P s z (charge x p m k g ch xs.length D s.pc) ∧ z.pc = s.pc+57 ∧
      Prepared x X y D g ch k xs p s z := by
  unfold pre at site
  obtain ⟨v,mv,pc,before,out,fr⟩ := placed h.valid h.input h.num h.den h.live
    (Compile.placed_left site)
  have tail := Compile.placed_right site
  rw [length,← pc] at tail
  have valid : Transfers.valid load := by
    simp [load,Transfers.valid,Transfers.dest,Transfers.src,List.nodup_cons]
  obtain ⟨z,r,bridge,cp⟩ := Transfers.execute valid (preload h fr) mv.live tail
  have keep (i : ℕ) (hi : (140 ≤ i ∧ i < 200) ∨ 257 ≤ i) : z.mem i = s.mem i :=
    (r.frame _ (by simp [Transfers.touched,Transfers.writes,Transfers.dest,load];omega)).trans
      (fr _ (by rw [mem_writes];omega))
  have frame (i : ℕ) (hi : 140 ≤ i) (lo : i < 200) : v.mem i = s.mem i :=
    fr _ (by rw [mem_writes];omega)
  have old (i : ℕ) (hi : i < 200) (nz : i ≠ 20) : z.mem i = v.mem i :=
    r.frame i (by simp [Transfers.touched,Transfers.writes,Transfers.dest,load];omega)
  have high := h.layout.high
  have clean : Guest.Clean x.f z.mem := fun i hi => (keep _ (by omega)).trans (h.clean i hi)
  have shape : Shape x z.mem := by
    cases before
    constructor <;> rw [old _ (by decide) (by decide)] <;> assumption
  have val : Value x p z.mem :=
    ⟨(old _ (by decide) (by decide)).trans out.1,(old _ (by decide) (by decide)).trans out.2⟩
  have packed : GramRAM.Packed z.mem g X y := by
    intro i hi j
    have := h.layout.colsHigh
    exact (keep _ (by omega)).trans (h.packed i hi j)
  have rows : TableAt z.mem ch xs.get := by
    intro i j
    have := h.layout.childHigh
    exact (keep _ (by omega)).trans (h.child i j)
  have same (i : ℕ) (hi : 140 ≤ i) (lo : i < 200) : Transfers.read v.mem i = s.mem i := by
    rw [Transfers.read,ite_eq_right (by omega)];exact frame _ hi lo
  have rank : s.mem 141 = (l:ℤ) := h.input.current.trans (congrArg Nat.cast h.rank)
  refine ⟨z,mv.join bridge,by rw [r.next,pc];rfl,keep,clean,val,shape,
    ⟨⟨?_,?_,?_,?_,packed⟩,?_⟩,?_,?_,?_,?_,rows⟩
  · exact (cp (r[210],r[160]) (by decide)).trans ((same 160 (by decide) (by decide)).trans h.ambient)
  · exact (cp (r[211],r[146]) (by decide)).trans ((same 146 (by decide) (by decide)).trans h.input.pointer)
  · exact (cp (r[212],r[180]) (by decide)).trans ((same 180 (by decide) (by decide)).trans h.cols)
  · exact (cp (r[216],r[141]) (by decide)).trans ((same 141 (by decide) (by decide)).trans rank)
  · exact (cp (r[217],r[174]) (by decide)).trans ((same 174 (by decide) (by decide)).trans h.atCut)
  · exact (cp (r[243],r[181]) (by decide)).trans ((same 181 (by decide) (by decide)).trans h.scale)
  · exact (cp (r[244],r[167]) (by decide)).trans ((same 167 (by decide) (by decide)).trans h.base)
  · exact (cp (r[233],r[168]) (by decide)).trans ((same 168 (by decide) (by decide)).trans h.count)
  · exact (cp (r[245],r[140]) (by decide)).trans ((same 140 (by decide) (by decide)).trans h.input.rank)

#print axioms pre
#print axioms placed
#print axioms prepare
end CVPRelease.LayerScale
