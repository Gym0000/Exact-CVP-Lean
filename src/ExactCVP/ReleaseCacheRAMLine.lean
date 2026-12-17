import ExactCVP.ReleaseCacheRAMCode

/-! # Pairing one frozen pivot with the complete original input -/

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

theorem line_sub (a : ℕ) (i : Fin n) : lineWrites (a+i.val*n) n ⊆ writes a n := by
  apply Finset.union_subset_union
  · intro x hx
    simp only [lineLocal, Finset.mem_union, mem_dotWrites, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rw [mem_bank]
    omega
  · apply rg_subset (Nat.le_add_right ..)
    have := Edge.row_end i n
    unfold cells
    omega

theorem packed_keep {b : ℕ} (h : Packed s b X y) (low : 257 < b)
    (sep : Disjoint (rg b ((n+1)*m)) (rg a (cells n)))
    (fr : SameOutside (writes a n) s u) : Packed u b X y := by
  intro j hj l
  have mem : b+j*m+l.val ∈ rg b ((n+1)*m) := Edge.row_mem b (⟨j,by omega⟩ : Fin (n+1)) l
  refine (fr _ ?_).trans (h j hj l)
  rw [writes, Finset.mem_union, mem_bank]
  exact fun bad => (Finset.disjoint_left.mp sep mem) (bad.resolve_left (by omega))

structure Sources (p q : ℕ) (X : Data m n) (y : Column m) (S : Table m n) (s : Memory) :
    Prop where
  dim : s 210 = (m : ℤ)
  count : s 216 = (n : ℤ)
  one : s 30 = 1
  base : s 32 = (q : ℤ)
  xs : Packed s q X y
  ys : Packed s p S.cols S.target

theorem Sources.keep (h : Sources p q X y S s) (lay : Layout W p q a m n)
    (fr : SameOutside (writes a n) s u) (one : u 30 = s 30) (base : u 32 = s 32) :
    Sources p q X y S u := by
  have := lay.low
  refine ⟨(fr 210 ?_).trans h.dim,(fr 216 ?_).trans h.count,one.trans h.one,
    base.trans h.base,packed_keep h.xs lay.qLow lay.originals fr,
    packed_keep h.ys lay.pLow lay.pivots fr⟩ <;>
    rw [writes,Finset.mem_union,mem_bank,mem_rg] <;> omega

theorem reset_exact (lay : Layout W p q a m n) (h : Sources p q X y S s) :
    ∃ u, ExactRun W (block resetOps) s u 2 {40,212} ∧
      u 40 = (n : ℤ) ∧ u 212 = (q : ℤ) := by
  have room := lay.room
  have qe := lay.qEnd
  have wn : addressBits n ≤ (W.env 0).width := address_word lay.count
  have wq : addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W resetOps s := by
    simp [resetOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.count, h.one, h.base, wn, wq, one]
    omega
  have wr : writesIn {40,212} resetOps s := by
    simp [resetOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_,ExactRun.ofBlock resetOps safe wr,?_,?_⟩ <;>
    simp [resetOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,h.count,h.one,h.base]

/-- A store overwrites the destination regardless of the previous magnitude. -/
theorem put_exact {b c : ℕ} {z : ℤ} (high : 257 < b) (top : b < W.hi) (endq : c+m ≤ W.hi)
    (hk : k < W.hi) (hz : bits z ≤ (W.env 0).width)
    (one : s 30 = 1) (num : s 40 = ((k+1 : ℕ) : ℤ)) (dim : s 210 = (m : ℤ))
    (src : s 212 = (c : ℤ)) (dst : s 33 = (b : ℤ)) (word : s 220 = z) :
    ∃ u, ExactRun W (block putOps) s u 4 (insert b {33,40,212}) ∧
      u 40 = (k : ℤ) ∧ u 212 = ((c+m : ℕ) : ℤ) ∧
      u 33 = ((b+1 : ℕ) : ℤ) ∧ u b = z := by
  have wb : addressBits b ≤ (W.env 0).width := address_word top.le
  have wc : addressBits c ≤ (W.env 0).width := address_word (i := c) (by omega)
  have wm : addressBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have wk : bits ((k : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word hk
  have w1 : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W putOps s := by
    simp [putOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, one, num, dim, src, dst, word,
      show 33 ≠ b by omega, show 40 ≠ b by omega, show 30 ≠ b by omega,
      show 210 ≠ b by omega, show 212 ≠ b by omega, wb, wc, wm, wk, w1, hz]
    omega
  have wr : writesIn (insert b {33,40,212}) putOps s := by
    simp [putOps,writesIn,Named.Op.lower,writeAddress,dst]
  refine ⟨_,ExactRun.ofBlock putOps safe wr,?_,?_,?_,?_⟩ <;>
    simp [putOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,one,num,dim,src,dst,word,
      show 33 ≠ b by omega, show 40 ≠ b by omega, show 30 ≠ b by omega,
      show 210 ≠ b by omega, show 212 ≠ b by omega, show b ≠ 33 by omega,
      show b ≠ 40 by omega, show b ≠ 212 by omega]

/-- The scan runs forwards with a descending count. The output prefix is already final. -/
structure Scan (p q a : ℕ) (X : Data m n) (y : Column m) (S : Table m n)
    (i : Fin n) (left : ℕ) (s : Memory) : Prop where
  data : Sources p q X y S s
  pivot : s 211 = ((p+i.val*m : ℕ) : ℤ)
  count : s 40 = (left : ℤ)
  src : s 212 = ((q+(n-left)*m : ℕ) : ℤ)
  dst : s 33 = ((a+i.val*n+(n-left) : ℕ) : ℤ)
  entries : ∀ j : Fin n, j.val < n-left → s (a+i.val*n+j.val) = dot (S.cols i) (X j)

variable {i : Fin n}

theorem Scan.control (h : Scan p q a X y S i k s) (lay : Layout W p q a m n) :
    Scan p q a X y S i k (s.update ctl 1) := by
  have hc : ctl ∈ writes a n := Finset.mem_union_left _ (mem_bank.mpr (by decide))
  have fr := (SameOutside.refl _ s).update hc 1
  have := lay.low
  refine ⟨h.data.keep lay fr ?_ ?_,?_,?_,?_,?_,fun j hj => ?_⟩ <;>
    simp [show ctl = 256 from rfl, Finsupp.update_apply,h.pivot,h.count,h.src,h.dst,
      h.entries, *]
  omega

#print axioms put_exact
end CVPRelease.CacheRAM
