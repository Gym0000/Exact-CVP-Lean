import ExactCVP.ReleaseCacheRAMPlaced

/-! # Physical handoff to the shear batch entry point -/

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

variable {T : ZM n n} {b dst : ℕ} {hk : k ≤ n} {C : LevelReuse.Cache n}

def shearPointers (a n b dst : ℕ) : ShearRAM.Pointers :=
  ⟨a,targets a n,b,dst⟩

theorem Materialized.cacheAt (h : Materialized a C s) (matrix : WordsAt s b (zm T))
    (dst : ℕ) : ShearRAM.CacheAt (shearPointers a n b dst) C T s :=
  ⟨Edge.tableAt_iff_words.mp h.entries,Edge.rowAt_iff_words.mp h.target,matrix⟩

/-- Only the cut, matrix pointer and downstream destination are extra inputs.
The cache pointers and full size are computed by the producer. -/
structure Resident (W : Window) (b dst k : ℕ) (T : ZM n n) (s : Memory) : Prop where
  cut : s 232 = (k : ℤ)
  mat : s 233 = (b : ℤ)
  dest : s 234 = (dst : ℤ)
  matrix : WordsAt s b (zm T)
  high : 257 < b
  top : b+n*n ≤ W.hi
  limit : dst ≤ W.hi

theorem Resident.keep {E : Finset ℕ} (h : Resident W b dst k T s)
    (fr : SameOutside E s u) (sep : Disjoint E (rg b (n*n)))
    (regs : ∀ l : ℕ, 232 ≤ l → l ≤ 234 → l ∉ E) :
    Resident W b dst k T u := by
  refine ⟨(fr 232 (regs _ (by decide) (by decide))).trans h.cut,
    (fr 233 (regs _ (by decide) (by decide))).trans h.mat,
    (fr 234 (regs _ (by decide) (by decide))).trans h.dest,
    wordsAt_frame h.matrix fr ?_,h.high,h.top,h.limit⟩
  rw [ShearRAM.matrix_length]
  exact sep

def handoffOps : Ops :=
  [.const r[41] 1, .mul r[210] r[216] r[41], .mul r[211] r[232] r[41],
   .mul r[212] r[230] r[41], .mul r[213] r[216] r[216], .add r[213] r[230] r[213],
   .mul r[214] r[233] r[41], .mul r[215] r[234] r[41]]

def handoffWrites := insert 41 (rg 210 6)

structure Ready (p q a b dst : ℕ) (D : ℤ) (X : Data m n) (y : Column m) (S : Table m n)
    (T : ZM n n) (hk : k ≤ n) (u : Memory) : Prop extends Built p q a D X y S u where
  resident : ShearRAM.CacheAt (shearPointers a n b dst) (LevelReuse.extract D X y S) T u
  batch : ShearRAM.BatchInput (shearPointers a n b dst) (LevelReuse.extract D X y S) T hk u

theorem Built.keep (h : Built p q a D X y S s) (lay : Layout W p q a m n)
    (fr : SameOutside handoffWrites s u) : Built p q a D X y S u := by
  have high : ∀ l : ℕ, 216 ≤ l → u l = s l := by
    intro l hl
    apply fr
    rw [handoffWrites,Finset.mem_insert,mem_rg]
    omega
  have lp := lay.pLow
  have lq := lay.qLow
  have la := lay.low
  refine ⟨⟨fun i j => (high _ (by omega)).trans (h.cache.entries i j),
    fun i => (high _ (by unfold targets; omega)).trans (h.cache.target i),
    fun i => (high _ (by unfold diagonals targets; omega)).trans (h.cache.diag i),
    fun i => (high _ (by unfold predecessors diagonals targets; omega)).trans (h.cache.prev i),
    (high _ (by unfold denominator predecessors diagonals targets; omega)).trans h.cache.den,
    h.cache.positive⟩,fun j hj l => (high _ (by omega)).trans (h.xs j hj l),
    fun j hj l => (high _ (by omega)).trans (h.ys j hj l),
    (fr 38 (by decide)).trans h.finalScale,(high 230 (by decide)).trans h.base,
    (high 231 (by decide)).trans h.origD,(high 216 le_rfl).trans h.count,
    (high ctl (by decide)).trans h.control⟩

theorem handoff_exact (lay : Layout W p q a m n) (built : Built p q a D X y S s)
    (extra : Resident W b dst k T s) (hk : k ≤ n) :
    ∃ u, ExactRun W (block handoffOps) s u 8 handoffWrites ∧ Ready p q a b dst D X y S T hk u := by
  have room := lay.room
  have top := lay.top
  unfold cells at top
  have high := extra.high
  have mat := extra.top
  have wn : addressBits n ≤ (W.env 0).width := address_word lay.count
  have wk : addressBits k ≤ (W.env 0).width := address_word (hk.trans lay.count)
  have wa : addressBits a ≤ (W.env 0).width := address_word (i := a) (by omega)
  have wb : addressBits b ≤ (W.env 0).width := address_word (i := b) (by omega)
  have wd : addressBits dst ≤ (W.env 0).width := address_word extra.limit
  have ws : bits ((n : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have w1 : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W handoffOps s := by
    simp [handoffOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,built.count,built.base,extra.cut,extra.mat,extra.dest,wn,wk,wa,wb,wd,ws,w1]
    omega
  have wr : writesIn handoffWrites handoffOps s := by
    simp [handoffOps,writesIn,Named.Op.lower,writeAddress,handoffWrites]
  have path := ExactRun.ofBlock handoffOps safe wr
  have out := built.keep lay path.frame
  have resident : WordsAt (evalBlock handoffOps s) b (zm T) := by
    apply wordsAt_frame extra.matrix path.frame
    apply Finset.disjoint_left.mpr
    intro l hl hr
    rw [handoffWrites,Finset.mem_insert,mem_rg] at hl
    rw [mem_rg] at hr
    omega
  have cache := out.cache.cacheAt resident dst
  refine ⟨_,path,out,cache,cache.batch hk ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    simp [handoffOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,built.count,built.base,
      extra.cut,extra.mat,extra.dest,shearPointers,targets]

#print axioms shearPointers
#print axioms handoffOps
#print axioms Materialized.cacheAt
#print axioms handoff_exact
end CVPRelease.CacheRAM
