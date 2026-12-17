import ExactCVP.ReleaseTreeHeadTrace

/-! # Realizability over arbitrary dirty RAM -/

namespace CVPRelease.TreeHead

open LinftySVP.Algorithm (Memory State Program bits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open EndLeaf (Request)

variable {d r D c : ℕ} {a : Args} {q : Request d r D c} {M : Maps (15*d) r}
    {m u v : Memory} {P : Program} {s t z : State}

/-- These are exactly the low cells provided by the caller. -/
def registers := rg 100 4 ∪ ({113} ∪ (rg 116 4 ∪ rg 150 9))

theorem mem_registers {i : ℕ} : i ∈ registers ↔ (100 ≤ i ∧ i ≤ 103) ∨ i = 113 ∨
    (116 ≤ i ∧ i ≤ 119) ∨ (150 ≤ i ∧ i ≤ 158) := by
  simp only [registers,Finset.mem_union,Finset.mem_singleton,mem_rg]
  omega

private theorem putWords (old : Memory) (base : ℕ) (xs : List ℤ) :
    ∃ m, WordsAt m base xs ∧ SameOutside (rg base xs.length) old m := by
  induction xs generalizing base with
  | nil => exact ⟨old,wordsAt_nil _ _,SameOutside.refl _ _⟩
  | cons x xs ih =>
    obtain ⟨u,h,f⟩ := ih (base+1)
    refine ⟨u.update base x,wordsAt_cons.mpr ⟨by simp,?_⟩,?_⟩
    · intro i
      rw [Finsupp.update_apply,ite_eq_right (show base+1+i.val ≠ base by omega)]
      exact h i
    · intro i hi
      rw [mem_rg,List.length_cons] at hi
      rw [Finsupp.update_apply,ite_eq_right (show i ≠ base by omega)]
      exact f i (by rw [mem_rg]; omega)

theorem install (a : Args) (q : Request d r D c) (old : Memory) :
    ∃ m, Header a d r m ∧ Durable a q m ∧ SameOutside registers old m := by
  obtain ⟨u,hd,f⟩ := putWords old 100 [d,r,a.j,a.k]
  let v := u.update 113 (a.p : ℤ)
  have g : SameOutside {113} u v := SameOutside.update_singleton u 113 (a.p : ℤ)
  obtain ⟨y,counts,h⟩ := putWords v 116 [a.cap,a.used,a.concat,a.remaining]
  obtain ⟨m,regs,l⟩ := putWords y 150
    [q.xs.length,a.sums,a.table,(15*d+r : ℕ),q.nOrig,a.rows,c,a.qs,LeafPorts.stride q]
  have small (i : ℕ) (hi : i ≤ 103) : m i = u i := by
    apply g.union_trans (h.union_trans l)
    simp only [Finset.mem_union, Finset.mem_singleton, mem_rg,List.length_cons,List.length_nil]
    omega
  have free : m 113 = a.p := by
    rw [(h.union_trans l) _ (by simp [mem_rg])]
    simp [v]
  simp only [wordsAt_cons,wordsAt_nil,and_true] at hd counts regs
  obtain ⟨d₁,r₁,j₁,k₁⟩ := hd
  obtain ⟨cap,used,base,rem⟩ := counts
  obtain ⟨N,S,T,n,o,R,C,Q,W⟩ := regs
  exact ⟨m,⟨⟨(small _ (by decide)).trans d₁,(small _ (by decide)).trans r₁,
    (small _ (by decide)).trans j₁,free⟩,(small _ le_rfl).trans k₁,
    (l _ (by simp [mem_rg])).trans cap,(l _ (by simp [mem_rg])).trans used,(l _ (by simp [mem_rg])).trans base,
    (l _ (by simp [mem_rg])).trans rem⟩,⟨N,S,T,n,o,R,C,Q,W⟩,f.union_trans (g.union_trans (h.union_trans l))⟩

/-- Keep caller counters and put all four arrays consecutively at b. -/
def packed (a : Args) (q : Request d r D c) (b len : ℕ) : Args :=
  let table := b+q.xs.length
  let rows := table+q.xs.length*(15*d+r-c)
  let qs := rows+len
  {a with sums := b, table := table, rows := rows, qs := qs, p := max 265 (qs+2*c)}

def payload (q : Request d r D c) (chart : List ℤ) :=
  LeafPorts.cumulative q ++ (q.xs.flatMap vw ++ (chart ++ q.base.leaf.problem.widths))

/-- Cells outside the four arrays and eighteen entry registers can
have any values, including all destinations and the whole allocation. -/
def Dirty (a : Args) (old m : Memory) : Prop :=
  ∀ i, i ∉ registers → (i < a.sums ∨ a.p ≤ i) → m i = old i

theorem pack (a : Args) (q : Request d r D c) (old : Memory) {b : ℕ}
    (high : 257 < b) (valid : Valid a q) (xs : List ℤ) :
    let x := packed a q b xs.length
    ∃ m, Entry x q m ∧ WordsAt m x.rows xs ∧ Dirty x old m := by
  intro x
  obtain ⟨v,h,f⟩ := putWords old b (payload q xs)
  obtain ⟨m,head,regs,g⟩ := install x q v
  have data : WordsAt m b (payload q xs) := by
    intro i
    exact (g _ (by rw [mem_registers]; omega)).trans (h i)
  have size : (LeafPorts.cumulative q).length = q.xs.length := List.length_ofFn
  simp only [payload,ReverseRAM.array_append,size,PickRow.flat_length] at data
  have fit : Fit x q := by
    constructor <;> simp only [x,packed] <;> omega
  have ok : Valid x q := ⟨valid.level,valid.full,valid.positive,valid.original⟩
  refine ⟨m,⟨head,regs,fit,ok,data.1,data.2.1,data.2.2.2⟩,data.2.2.1,?_⟩
  intro i hi out
  refine (g i hi).trans (f i ?_)
  simp only [x,packed,mem_rg,payload,List.length_append,PickRow.flat_length,size,
    q.base.leaf.problem.widths_length] at out ⊢
  omega

theorem packed_input (a : Args) (q : Request d r D c) (old : Memory) {b : ℕ}
    (high : 257 < b) (valid : Valid a q) (zero : c = 0 ∨ d = 0 ∨ r = 0) :
    let x := packed a q b (c*(2+2*(15*d+r)))
    ∃ m, Entry x q m ∧ ReadyRows x q m ∧ Dirty x old m := by
  have h := pack a q old high valid q.base.leaf.problem.rows
  rw [q.base.leaf.problem.rows_length] at h
  obtain ⟨m,h,data,f⟩ := h
  exact ⟨m,h,(readyRows_iff (by simp only [packed]; omega) valid.full).mpr ⟨data,zero⟩,f⟩

namespace Cached

def chartWords (q : Request d r D c) :=
  zm (ShearRAM.cacheLines (cache q) q.hk) ++ vw (ShearRAM.cacheTargets (cache q) q.hk)

theorem payload_independent (q : Request d r D c) (M : Maps (15*d) r) :
    payload (keyed q M) (chartWords (keyed q M)) = payload q (chartWords q) := by
  rw [payload,payload,pairs_eq]
  rfl

theorem packed_input (a : Args) (q : Request d r D c) (old : Memory) {b : ℕ}
    (high : 257 < b) (valid : Valid a q) :
    let x := packed a q b (c*(15*d+r)+c)
    ∃ m, Entry x q m ∧ Chart x q m ∧ Dirty x old m := by
  have h := pack a q old high valid (chartWords q)
  have len : (chartWords q).length = c*(15*d+r)+c := by
    rw [chartWords,List.length_append,ShearRAM.matrix_length,vw,List.length_ofFn]
  rw [len] at h
  obtain ⟨m,h,data,f⟩ := h
  rw [chartWords,ReverseRAM.array_append,ShearRAM.matrix_length] at data
  exact ⟨m,h,⟨by simp only [packed]; omega,by simp only [packed]; omega,data.1,data.2⟩,f⟩

end Cached

#print axioms install
#print axioms packed_input
#print axioms Cached.payload_independent
#print axioms Cached.packed_input
end CVPRelease.TreeHead
