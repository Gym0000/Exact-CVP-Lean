import ExactCVP.ReleaseLeafPortsInput

/-! # A contiguous, jointly realizable source layout over arbitrary old memory -/

namespace CVPRelease.LeafPorts

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open EndLeaf (Request)

open CVP.BinaryFiber CVPBase RationalChart

variable {d r D c k pc : ℕ} {q : Request d r D c} {a : Bases} {m u : Memory}
    {s z : State} {P : Program}

def packed (p n c N : ℕ) : Bases :=
  let table := p + N
  let rows := table + N*(n-c)
  let qs := rows + c*(2+2*n)
  let mat := qs + 2*c
  ⟨p, table, rows, qs, mat, mat+n*n⟩

theorem packed_layout (q : Request d r D c) {p : ℕ} (high : 257 < p) :
    Layout q (packed p (15*d+r) c q.xs.length) := by
  constructor <;> simp only [packed] <;> omega

/-- Raw source image. Both row orderings are the ones read by the consumer. -/
def payload (q : Request d r D c) :=
  cumulative q ++ (q.xs.flatMap vw ++ (q.base.leaf.problem.rows ++
    (q.base.leaf.problem.widths ++ zm (Shear.T q.M q.J))))

theorem payload_end (q : Request d r D c) (p : ℕ) :
    p + (payload q).length = (packed p (15*d+r) c q.xs.length).free := by
  simp only [payload,List.length_append,show (cumulative q).length = q.xs.length from
    List.length_ofFn,PickRow.flat_length,q.base.leaf.problem.rows_length,
    q.base.leaf.problem.widths_length,ShearRAM.matrix_length,packed]
  omega

theorem payload_iff (p : ℕ) :
    let a := packed p (15*d+r) c q.xs.length
    WordsAt m p (payload q) ↔ Arrays q a m := by
  intro a
  simp only [payload,ReverseRAM.array_append,show (cumulative q).length = q.xs.length from
    List.length_ofFn,PickRow.flat_length,q.base.leaf.problem.rows_length,
    q.base.leaf.problem.widths_length]
  simp only [cumulative,CenterRAM.coord_fields,← PickRow.cumulative_iff]
  constructor
  · rintro ⟨s,t,rwds,qs,mat⟩
    exact ⟨⟨s,t⟩,rwds,qs,mat⟩
  · intro h
    exact ⟨h.shared.cumulative,h.shared.records,h.rows,h.pairs,h.matrix⟩

def registers : Finset ℕ := {221} ∪ rg 223 8 ∪ rg 251 2 ∪ {254}

/-- Memory witnesses for the caller. These are separate from the machine. -/
private theorem install (old : Memory) (b : ℕ) (xs : List ℤ) :
    ∃ m, WordsAt m b xs ∧ SameOutside (rg b xs.length) old m := by
  induction xs generalizing b with
  | nil => exact ⟨old,wordsAt_nil _ _,SameOutside.refl _ _⟩
  | cons v xs ih =>
    obtain ⟨u,h,f⟩ := ih (b+1)
    refine ⟨u.update b v,wordsAt_cons.mpr ⟨by simp,?_⟩,?_⟩
    · intro i
      rw [Finsupp.update_apply,ite_eq_right (show b+1+i.val ≠ b by omega)]
      exact h i
    · intro j hj
      rw [mem_rg,List.length_cons] at hj
      rw [Finsupp.update_apply,ite_eq_right (show j ≠ b by omega)]
      exact f j (by rw [mem_rg]; omega)

theorem register_input (x : Params) (old : Memory) :
    ∃ m, x.Regs m ∧ SameOutside registers old m := by
  let v := old.update 221 (x.N : ℤ)
  obtain ⟨u,first,f⟩ := install v 223 [x.a.sums,x.a.table,x.n,x.orig,x.a.free,x.a.rows,x.a.mat,x.k]
  obtain ⟨y,last,g⟩ := install u 251 [x.cut,x.a.qs]
  let m := y.update 254 (x.stride : ℤ)
  have tail : SameOutside {254} y m := SameOutside.update_singleton y 254 (x.stride : ℤ)
  have fr : SameOutside registers old m :=
    (((SameOutside.update_singleton old 221 (x.N : ℤ)).union_trans f).union_trans g).union_trans tail
  have keep : ∀ l, l < 251 → m l = u l := by
    intro l hl
    apply (g.union_trans tail)
    simp only [Finset.mem_union,Finset.mem_singleton,mem_rg]
    omega
  have cn : m 221 = (x.N : ℤ) := by
    rw [keep 221 (by decide),f 221 (by rw [mem_rg]; omega)]
    simp [v]
  simp only [wordsAt_cons,wordsAt_nil,and_true] at first last
  obtain ⟨sm,tb,n,o,free,rs,mat,k⟩ := first
  exact ⟨m,⟨cn,(keep _ (by decide)).trans sm,(keep _ (by decide)).trans tb,
    (keep _ (by decide)).trans n,(keep _ (by decide)).trans o,(keep _ (by decide)).trans free,
    (keep _ (by decide)).trans rs,(keep _ (by decide)).trans mat,(keep _ (by decide)).trans k,
    (tail _ (by decide)).trans last.1,(tail _ (by decide)).trans last.2,by simp [m]⟩,fr⟩

/-- The caller can keep all other low words, the tape, the vector and
all old outputs word for word. No part of the proof installs random tags. -/
theorem packed_input (q : Request d r D c) {p : ℕ} (high : 257 < p) (k : ℕ) (old : Memory) :
    let a := packed p (15*d+r) c q.xs.length
    ∃ m, Layout q a ∧ Input q a k m ∧ WordsAt m p (payload q) ∧
      SameOutside (registers ∪ rg p (payload q).length) old m ∧
      (∀ j, a.free ≤ j → m j = old j) ∧ (∀ j ∈ writes, m j = old j) := by
  intro a
  obtain ⟨v,h,f⟩ := install old p (payload q)
  obtain ⟨m,regs,g⟩ := register_input (params q a k) v
  have data : WordsAt m p (payload q) := by
    apply wordsAt_frame h g
    apply Finset.disjoint_left.mpr
    simp only [registers,Finset.mem_union,Finset.mem_singleton,mem_rg]
    intro i hi lo
    omega
  have fr : SameOutside (registers ∪ rg p (payload q).length) old m :=
    by rw [Finset.union_comm]; exact f.union_trans g
  refine ⟨m,packed_layout q high,⟨regs,(payload_iff p).mp data⟩,data,fr,?_,?_⟩
  · intro j hj
    have e : p+(payload q).length = a.free := payload_end ..
    apply fr
    simp only [registers,Finset.mem_union,Finset.mem_singleton,mem_rg]
    omega
  · intro j hj
    rw [mem_writes] at hj
    apply fr
    simp only [registers,Finset.mem_union,Finset.mem_singleton,mem_rg]
    omega

#print axioms packed
#print axioms registers
#print axioms packed_layout
#print axioms payload_end
#print axioms payload_iff
#print axioms register_input
#print axioms packed_input

end CVPRelease.LeafPorts
