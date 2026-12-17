import ExactCVP.ReleaseCacheRAMRow

/-! # Bootstrapping the output from the shape and D alone -/

namespace CVPRelease.CacheRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column Table dot basis)
open GramRAM (Packed Small DotInput DotLayout GramLayout dotText dotTicks dotWrites
  dotWidth dot_bits dot_fits dot_exact mem_dotWrites Placed code)
open Edge (ExactRun RowAt Fits)

variable {W : Window} {s u : Memory} {p q a m n w k : ℕ} {D : ℤ}
  {X : Data m n} {y : Column m} {S : Table m n}

def startWrites : Finset ℕ := {30,31,32,33,38,39}
def ptrWrites : Finset ℕ := {34,35,36,37}

theorem start_exact (lay : Layout W p q a m n) (h : Input p q a D X y S s) :
    ∃ u, ExactRun W (block startOps) s u 6 startWrites ∧
      u 30 = 1 ∧ u 31 = (n : ℤ) ∧ u 32 = (q : ℤ) ∧ u 33 = (a : ℤ) ∧
      u 38 = 1 ∧ u 39 = (a : ℤ) := by
  have room := lay.room
  have qe := lay.qEnd
  have top := lay.top
  have wn : addressBits n ≤ (W.env 0).width := address_word lay.count
  have wq : addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have wa : addressBits a ≤ (W.env 0).width := address_word (i := a) (by omega)
  have w1 : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W startOps s := by
    simp [startOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,h.count,h.original,h.dest,wn,wq,wa,w1]
    omega
  have written : writesIn startWrites startOps s := by
    simp [startOps,writesIn,Named.Op.lower,writeAddress,startWrites]
  refine ⟨_,ExactRun.ofBlock startOps safe written,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [startOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,h.count,h.original,h.dest]

theorem pointers_exact (lay : Layout W p q a m n)
    (count : s 216 = (n : ℤ)) (dest : s 230 = (a : ℤ)) :
    ∃ u, ExactRun W (block pointersOps) s u 5 ptrWrites ∧
      u 34 = (targets a n : ℤ) ∧ u 35 = (diagonals a n : ℤ) ∧
      u 36 = (predecessors a n : ℤ) ∧ u 37 = (denominator a n : ℤ) := by
  have room := lay.room
  have top := lay.top
  unfold cells at top
  have wn : addressBits n ≤ (W.env 0).width := address_word lay.count
  have wa : addressBits a ≤ (W.env 0).width := address_word (i := a) (by omega)
  have ws : bits ((n : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have wt : bits ((a : ℤ)+n*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul,← Nat.cast_add]
    exact address_word (by omega)
  have we : bits ((a : ℤ)+n*n+n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul,← Nat.cast_add,← Nat.cast_add]
    exact address_word (by omega)
  have wd : bits ((a : ℤ)+n*n+n+n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul,← Nat.cast_add,← Nat.cast_add,← Nat.cast_add]
    exact address_word (by omega)
  have safe : safeBlock W pointersOps s := by
    simp [pointersOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,count,dest,wn,wa,ws,wt,we,wd]
    omega
  have written : writesIn ptrWrites pointersOps s := by
    simp [pointersOps,writesIn,Named.Op.lower,writeAddress,ptrWrites]
  refine ⟨_,ExactRun.ofBlock pointersOps safe written,?_,?_,?_,?_⟩ <;>
    simp [pointersOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,count,dest,
      denominator,predecessors,diagonals,targets]

theorem save_exact (lay : Layout W p q a m n) (den : s 231 = D)
    (ptr : s 37 = (denominator a n : ℤ)) (small : bits D ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block saveOps) s u 1 {denominator a n} ∧ u (denominator a n) = D := by
  have room := lay.room
  have top := lay.top
  rw [← end_eq] at top
  have wp : addressBits (denominator a n) ≤ (W.env 0).width :=
    address_word (i := denominator a n) (by omega)
  have safe : safeBlock W saveOps s := by
    simp [saveOps,safeBlock,safeOp,Named.Op.lower,instruction,operands,memoryAddresses,
      den,ptr,small,wp]
    omega
  have written : writesIn {denominator a n} saveOps s := by
    simp [saveOps,writesIn,Named.Op.lower,writeAddress,ptr]
  refine ⟨_,ExactRun.ofBlock saveOps safe written,?_⟩
  simp [saveOps,evalBlock,Named.Op.lower,eval,den,ptr]

/-- The scale in register 38 is a loop-carried value, including at the final cut. -/
structure Outer (p q a : ℕ) (D : ℤ) (X : Data m n) (y : Column m) (S : Table m n)
    (left : ℕ) (s : Memory) : Prop where
  data : Sources p q X y S s
  ptr : Pointers p a m n (n-left) left s
  dst : s 33 = ((a+(n-left)*n : ℕ) : ℤ)
  scale : s 38 = GramInteger.scale X S (n-left) (Nat.sub_le ..)
  den : s (denominator a n) = D
  rows : ∀ i : Fin n, i.val < n-left → RowAtCache a X y S i s

theorem scale_congr {i j : ℕ} {hi : i ≤ n} {hj : j ≤ n} (eq : i = j) :
    GramInteger.scale X S i hi = GramInteger.scale X S j hj := by subst i; rfl

theorem init_exact (lay : Layout W p q a m n) (h : Input p q a D X y S s)
    (den : bits D ≤ (W.env 0).width) :
    ∃ u, ExactRun W initText s u 12 (writes a n) ∧ Outer p q a D X y S n u := by
  obtain ⟨v,first,one,cnt,base,dst,prev,load⟩ := start_exact lay h
  obtain ⟨z,next,t,e,d,r⟩ := pointers_exact lay ((first.frame 216 (by decide)).trans h.count)
    ((first.frame 230 (by decide)).trans h.dest)
  obtain ⟨u,last,word⟩ := save_exact lay ((next.frame 231 (by decide)).trans
    ((first.frame 231 (by decide)).trans h.den)) r den
  have low := lay.low
  have hi : 257 < denominator a n := by unfold denominator predecessors diagonals targets; omega
  have sub : ({denominator a n} : Finset ℕ) ⊆ writes a n := by
    apply Finset.singleton_subset_iff.mpr
    apply Finset.mem_union_right
    rw [mem_rg,← end_eq]
    unfold denominator predecessors diagonals targets
    omega
  have sub₁ : startWrites ⊆ writes a n := by
    apply Finset.Subset.trans _ Finset.subset_union_left
    intro x hx
    simp only [startWrites, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_bank]
    omega
  have sub₂ : ptrWrites ⊆ writes a n := by
    apply Finset.Subset.trans _ Finset.subset_union_left
    intro x hx
    simp only [ptrWrites, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_bank]
    omega
  have path := (first.enlarge sub₁).seq ((next.enlarge sub₂).seq (last.enlarge sub))
  have keep : ∀ x : ℕ, x ≤ 231 → u x = z x :=
    fun x _ => last.frame _ (by rw [Finset.mem_singleton]; omega)
  have prior : ∀ x : ℕ, x ≤ 231 → x ∉ ptrWrites → u x = v x :=
    fun x l hx => (keep x l).trans (next.frame _ hx)
  have input : ∀ x : ℕ, 210 ≤ x → x ≤ 231 → u x = s x := by
    intro x lo up
    refine (prior x up ?_).trans (first.frame x ?_) <;>
      simp only [ptrWrites,startWrites,Finset.mem_insert,Finset.mem_singleton] <;> omega
  have data : Sources p q X y S u :=
    ⟨(input 210 (by decide) (by decide)).trans h.dim,
      (input 216 (by decide) (by decide)).trans h.count,(prior 30 (by decide) (by decide)).trans one,
      (prior 32 (by decide) (by decide)).trans base,packed_keep h.xs lay.qLow lay.originals path.frame,
      packed_keep h.ys lay.pLow lay.pivots path.frame⟩
  refine ⟨u,path,data,?_,?_,?_,word,fun i hi' => by omega⟩
  · rw [Nat.sub_self]
    refine ⟨?_,(prior 31 (by decide) (by decide)).trans cnt,?_,?_,?_,?_⟩
    · simpa using (input 211 (by decide) (by decide)).trans h.pivot
    · exact (keep 34 (by decide)).trans t
    · exact (keep 35 (by decide)).trans e
    · exact (keep 36 (by decide)).trans d
    · simpa using (prior 39 (by decide) (by decide)).trans load
  · simpa using (prior 33 (by decide) (by decide)).trans dst
  · exact ((prior 38 (by decide) (by decide)).trans prev).trans
      (scale_congr (hi := Nat.zero_le n) (Nat.sub_self n).symm)

#print axioms init_exact
end CVPRelease.CacheRAM
