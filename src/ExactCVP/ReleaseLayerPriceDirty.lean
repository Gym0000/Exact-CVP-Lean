import ExactCVP.ReleaseLayerPriceResident

/-! # Publication without any initial cleanliness assumption -/

namespace CVPRelease.LayerPrice

open LinftySVP.Algorithm (State Program Memory bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open ForestArgs (Args)
open GramCore (Data Column)
open GramRebase (cache Represents)
open Spec (Basis Coeff)
open PickScan (Fraction)
open LayerTables (plan Context wire bump prefixCode prefixFee)
open RSA.RAM.Lib.Compose (Runs)
open scoped RSA.Machine.Primitives

variable {m k g ch G w : ℕ} {x : Args} {p : Fraction} {Q : ℚ} {D : ℤ}
    {P : Program} {s v u z : State} {X : Data m (15*x.d+x.tail)} {y : Column m}
    {xs : List (Coeff (15*x.d+x.tail-k))}
    {A : Basis m (15*x.d+x.tail)} {t : Fin m → ℚ}

theorem weight_keep {N i : ℕ} {f l : ℕ} (hi : 256 < i ∧ i < f ∨ 140 ≤ i ∧ i < 150 ∨ i = 184)
    (high : 265 ≤ f) : i ∉ weightWrites f m l k N := by
  rw [weightWrites,initialWrites,Finset.mem_union,Finset.mem_union,
    LayerScale.mem_writes,WeightFrame.mem_writes]
  simp [Transfers.touched,Transfers.writes,Transfers.dest,LayerScale.load]
  omega

theorem connect (h : Context x p G xs.length m k)
    (addr : s.mem 184 = (G:ℤ)) (cells : CacheRAM.Materialized G (cache D X y) s.mem)
    (before : SameOutside (weightWrites x.f m (15*x.d+x.tail) k xs.length) s.mem v.mem)
    (shape : ForestArgs.Shape x v.mem) (val : LayerScale.Value x p v.mem)
    (ports : WeightFrame.Ports x.f m (15*x.d+x.tail) k xs.length x.n v.mem)
    (live : v.halted = false) :
    let a := plan x p G xs.length m k h
    ∃ z, Segment buildChart v z (chartWrites a) (LayerTables.charge a (cache D X y) v.pc) ∧
      ChartPack.Output a (cache D X y) z.mem := by
  intro a
  have src : v.mem 184 = (a.g:ℤ) :=
    (before _ (weight_keep (.inr (.inr rfl)) h.high)).trans addr
  have valid : Transfers.valid wire := by
    simp [wire,Transfers.valid,Transfers.src,Transfers.dest,List.nodup_cons]
  have small : Transfers.bounded wire (a.g.size+bits a.num+bits a.den) v.mem := by
    simp only [Transfers.bounded,wire,List.forall_mem_cons,List.not_mem_nil,
      IsEmpty.forall_iff,implies_true,and_true]
    change bits (v.mem 184) ≤ _ ∧ bits (v.mem 56) ≤ _ ∧ bits (v.mem 57) ≤ _
    rw [src, Setup.bits_nat, show v.mem 56 = a.num from val.1,show v.mem 57 = a.den from val.2]
    omega
  obtain ⟨u,link,cp⟩ := Segment.copy valid small live
  have keep : LayerTables.Kept v u := by
    constructor <;> intros <;> apply link.frame <;>
      simp [wire,Transfers.touched,Transfers.writes,Transfers.dest] <;> omega
  have old : CacheRAM.Materialized G (cache D X y) u.mem := by
    have base := h.base
    have room := h.room
    apply SpineRAM.cache_keep cells
    intro i lo hi
    exact (keep.high i (by omega)).trans (before _ (weight_keep (.inl (by omega)) h.high))
  have input : ChartPack.Input a (cache D X y) u.mem := by
    refine ⟨old,?_,?_,?_,?_,?_,?_,?_,
      (cp (r[210],r[184]) (by decide)).trans src,
      (cp (r[212],r[56]) (by decide)).trans val.1,
      (cp (r[213],r[57]) (by decide)).trans val.2⟩
    all_goals rw [keep.low _ (by decide) (by decide)]
    exacts [shape.split,shape.suffix,shape.inner,ports.free,ports.rank,ports.original,ports.cut]
  obtain ⟨z,j,run⟩ := ChartPack.placed input link.live (EndLeaf.Boundary.host_at u.pc ChartPack.text [])
  have tail : Segment ChartPack.text u z (ChartPack.writes a) (a.cost (cache D X y) u.pc) :=
    ⟨⟨_,j,run.paid.toReturn⟩,run.polynomial.2.1⟩
  have pc : u.pc = v.pc + 4 := link.pc
  rw [pc] at tail
  exact ⟨z,link.join tail,run.output⟩

/-- Exactly the weight data, descriptors and shared chart that survive
publication. The weight result is recorded at its own physical boundary. -/
structure Published (x : Args) (X : Data m (15*x.d+x.tail)) (y : Column m) (D : ℤ)
    (k G : ℕ) (xs : List (Coeff (15*x.d+x.tail-k))) (p : Fraction) (Q : ℚ)
    (h : Context x p G xs.length m k) (z : State) : Prop where
  weights : ∃ v : State, WeightFrame.Result x.f X y D k xs (Pick.qSq Q x.n x.i) x.n v.mem ∧
    (∀ i, 150 ≤ i → i ≤ 156 → i ≠ 155 → z.mem i = v.mem i) ∧
    (∀ i, 256 < i → i < (plan x p G xs.length m k h).F → z.mem i = v.mem i)
  chart : ChartPack.Shared (plan x p G xs.length m k h) (cache D X y) z.mem
  next : z.mem 113 = ((plan x p G xs.length m k h).next:ℤ)
  free : z.mem 146 = ((plan x p G xs.length m k h).next:ℤ)
  count : z.mem 150 = (xs.length:ℤ)

theorem publish (h : Context x p G xs.length m k)
    (ports : WeightFrame.Result x.f X y D k xs (Pick.qSq Q x.n x.i) x.n v.mem)
    (fr : SameOutside (chartWrites (plan x p G xs.length m k h)) v.mem u.mem)
    (out : ChartPack.Output (plan x p G xs.length m k h) (cache D X y) u.mem)
    (live : u.halted = false) :
    let a := plan x p G xs.length m k h
    ∃ z, Segment (transfer bump) u z (Transfers.touched bump) (Transfers.price bump a.next.size) ∧
      Published x X y D k G xs p Q h z := by
  intro a
  have valid : Transfers.valid bump := by simp [bump,Transfers.valid,Transfers.src,Transfers.dest]
  have small : Transfers.bounded bump a.next.size u.mem := by
    simp only [Transfers.bounded,bump,List.forall_mem_cons,List.not_mem_nil,
      IsEmpty.forall_iff,implies_true,and_true]
    change bits (u.mem 113) ≤ _
    rw [out.next]
    exact le_rfl
  obtain ⟨z,r,copy⟩ := Segment.copy valid small live
  have same (i : ℕ) (lo : 146 < i) : z.mem i = u.mem i :=
    r.frame _ (by simp [bump,Transfers.touched,Transfers.writes,Transfers.dest];omega)
  have low (i : ℕ) (lo : 150 ≤ i) (hi : i ≤ 156) (ne : i ≠ 155) : z.mem i = v.mem i := by
    refine (same i (by omega)).trans (fr i ?_)
    rw [chartWrites,Finset.mem_union,not_or]
    exact ⟨by simp [wire,Transfers.touched,Transfers.writes,Transfers.dest];omega,
      ChartPack.reserved (by omega) (by omega) ne (by omega) (by omega)⟩
  have upper (i : ℕ) (lo : 256 < i) (hi : i < a.F) : z.mem i = v.mem i := by
    refine (same i (by omega)).trans (fr i ?_)
    rw [chartWrites,Finset.mem_union,ChartPack.high_iff lo]
    exact not_or.mpr ⟨by simp [wire,Transfers.touched,Transfers.writes,Transfers.dest];omega,
      fun hit => (not_le.mpr hi) hit.1⟩
  have ptr : z.mem 146 = u.mem 113 := copy (r[146],r[113]) (by decide)
  refine ⟨z,r,⟨v,ports,low,upper⟩,out.shared.keep ?_,
    (r.frame 113 (by decide)).trans out.next,ptr.trans out.next,
    (low 150 (by decide) (by decide) (by decide)).trans ports.ports.count⟩
  intro i hi
  change i ∈ ChartPack.retained a at hi
  rw [ChartPack.mem_retained] at hi
  have := a.front
  have base : a.F ≤ a.pairs := by unfold ChartPack.Plan.pairs ChartPack.Plan.delta ChartPack.Plan.target; omega
  exact same i (by omega)

/-- This construction permits arbitrary values at, within and beyond
the allocation. It uses the same fixed image as the clean-tail path. -/
theorem dirty_segment (h : Context x p G xs.length m k)
    (entry : Resident x X y D g ch k xs p s)
    (addr : s.mem 184 = (G:ℤ)) (cells : CacheRAM.Materialized G (cache D X y) s.mem)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q) :
    ∃ z, Segment text s z (writes h) (prefixFee x p X y D g ch k G xs h s.pc) ∧
      Published x X y D k G xs p Q h z := by
  obtain ⟨v,pre,shape,val,ports⟩ := entry.weighted rep full pos eq
  obtain ⟨u,chart,out⟩ := connect h addr cells pre.frame shape val ports.ports pre.live
  obtain ⟨z,last,ready⟩ := publish h ports chart.frame out chart.live
  have pc : v.pc = s.pc+523 := pre.pc
  rw [pc] at chart
  exact ⟨z,(pre.join chart).join last,ready⟩

#print axioms connect
#print axioms publish
#print axioms dirty_segment
end CVPRelease.LayerPrice
