import ExactCVP.ReleaseCacheRAMScan

/-! # Reading back the diagonal and advancing all row pointers -/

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

/-- The addresses for the current row. The diagonal pointer moves by n+1. -/
structure Pointers (p a m n i left : ℕ) (s : Memory) : Prop where
  pivot : s 211 = ((p+i*m : ℕ) : ℤ)
  count : s 31 = (left : ℤ)
  target : s 34 = ((targets a n+i : ℕ) : ℤ)
  diag : s 35 = ((diagonals a n+i : ℕ) : ℤ)
  prev : s 36 = ((predecessors a n+i : ℕ) : ℤ)
  load : s 39 = ((a+i*n+i : ℕ) : ℤ)

def closeWrites (a n i : ℕ) : Finset ℕ :=
  {38, targets a n+i, diagonals a n+i, predecessors a n+i}

def bumpWrites : Finset ℕ := {34,35,36,39,211,31}

theorem close_exact {b c d r : ℕ} {t z e : ℤ}
    (lo : 257 < r) (rb : r < b) (bc : b < c) (cd : c < d) (top : d < W.hi)
    (target : s 34 = (b : ℤ)) (diag : s 35 = (c : ℤ)) (prev : s 36 = (d : ℤ))
    (load : s 39 = (r : ℤ)) (word : s 220 = t) (old : s 38 = z) (fresh : s r = e)
    (ht : bits t ≤ (W.env 0).width) (hz : bits z ≤ (W.env 0).width)
    (he : bits e ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block closeOps) s u 4 {38,b,c,d} ∧
      u b = t ∧ u c = e ∧ u d = z ∧ u 38 = e := by
  have wb : addressBits b ≤ (W.env 0).width := address_word (i := b) (by omega)
  have wc : addressBits c ≤ (W.env 0).width := address_word (i := c) (by omega)
  have wd : addressBits d ≤ (W.env 0).width := address_word top.le
  have wr : addressBits r ≤ (W.env 0).width := address_word (i := r) (by omega)
  have safe : safeBlock W closeOps s := by
    simp [closeOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,target,diag,prev,load,word,old,fresh,wb,wc,wd,wr,ht,hz,he,
      show 35 ≠ b by omega,show 35 ≠ d by omega,show 36 ≠ b by omega,
      show 38 ≠ b by omega,show 39 ≠ b by omega,show 39 ≠ d by omega,
      show r ≠ b by omega,show r ≠ d by omega]
    omega
  have written : writesIn {38,b,c,d} closeOps s := by
    simp [closeOps,writesIn,Named.Op.lower,writeAddress,eval,Finsupp.update_apply,
      target,diag,prev,show 35 ≠ b by omega,show 35 ≠ d by omega,show 36 ≠ b by omega]
  refine ⟨_,ExactRun.ofBlock closeOps safe written,?_,?_,?_,?_⟩ <;>
    simp [closeOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
      target,diag,prev,load,word,old,fresh,
      show 35 ≠ b by omega,show 35 ≠ d by omega,show 36 ≠ b by omega,
      show 38 ≠ b by omega,show 39 ≠ b by omega,show 39 ≠ d by omega,
      show r ≠ b by omega,show r ≠ d by omega,show b ≠ c by omega,show d ≠ c by omega,
      show b ≠ d by omega,show b ≠ 38 by omega,show d ≠ 38 by omega,show 38 ≠ c by omega]

theorem bump_exact (lay : Layout W p q a m n) (i : Fin n) (hk : k < n)
    (dim : s 210 = (m : ℤ)) (count : s 216 = (n : ℤ)) (one : s 30 = 1)
    (ptr : Pointers p a m n i.val (k+1) s) :
    ∃ u, ExactRun W (block bumpOps) s u 7 bumpWrites ∧
      Pointers p a m n (i.val+1) k u := by
  have lo := lay.low
  have top := lay.top
  unfold cells at top
  have endp := (lay.pair i 0 (Nat.zero_le _)).pEnd
  have lt := Edge.flat_bound i i
  have wm : addressBits m ≤ (W.env 0).width := address_word lay.dim
  have wn : addressBits n ≤ (W.env 0).width := address_word lay.count
  have wp : addressBits (p+i.val*m) ≤ (W.env 0).width :=
    address_word (i := p+i.val*m) (by omega)
  have w1 : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wk : bits ((k : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (hk.trans_le lay.count)
  have wt : bits ((targets a n : ℤ)+i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by unfold targets; omega)
  have we : bits ((diagonals a n : ℤ)+i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by unfold diagonals targets; omega)
  have wd : bits ((predecessors a n : ℤ)+i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by unfold predecessors diagonals targets; omega)
  have wr : bits ((a : ℤ)+i.val*n+i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul,← Nat.cast_add,← Nat.cast_add]
    exact address_word (by omega)
  have wr' : bits ((a : ℤ)+i.val*n+i.val+n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul,← Nat.cast_add,← Nat.cast_add,← Nat.cast_add]
    exact address_word (by omega)
  have pv : bits ((p : ℤ)+i.val*m) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul,← Nat.cast_add]
    exact wp
  have safe : safeBlock W bumpOps s := by
    simp [bumpOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,dim,count,one,ptr.pivot,ptr.count,ptr.target,ptr.diag,ptr.prev,
      ptr.load,wm,wn,pv,w1,wk,wt,we,wd,wr,wr']
    omega
  have written : writesIn bumpWrites bumpOps s := by
    simp [bumpOps,writesIn,Named.Op.lower,writeAddress,bumpWrites]
  refine ⟨_,ExactRun.ofBlock bumpOps safe written,?_⟩
  constructor <;>
    simp [bumpOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,dim,count,one,
      ptr.pivot,ptr.count,ptr.target,ptr.diag,ptr.prev,ptr.load] <;> ring

#print axioms close_exact
#print axioms bump_exact
end CVPRelease.CacheRAM
