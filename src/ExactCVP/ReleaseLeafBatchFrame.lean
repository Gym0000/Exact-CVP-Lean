import ExactCVP.ReleaseLeafBatchCode

/-! The saved fields and a frame independent of the random output. -/

namespace CVPRelease.LeafBatch

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Bases)
open EndLeaf (Request FreshLayout FreshInput FreshExecution freshWrites freshText)
open CVPRelease.Flow (Segment Exit)

variable {d r D c : ℕ}
variable {J : Job d r D c} {m u v : Memory} {i j : ℕ} {s z : State} {P : Program}

def saveSet := rg 101 10
def nextSet := ({101,219,249,251} : Finset ℕ) ∪ rg 200 2 ∪ rg 210 5
def scanSet := insert 256 (rg 111 4)

/-- Every change outside the low bank belongs to the one reused tape,
the one temporary vector, or the interval of returned records. -/
def area (J : Job d r D c) (i j : ℕ) :=
  (rg 20 237 ∪ rg J.a.src J.q.reader.count ∪ rg J.a.vec (15*d+r)) ∪
    rg (J.ptr i) (j * (15*d+r))

theorem low_area {l : ℕ} (lo : 20 ≤ l) (hi : l ≤ 256) : l ∈ area J i j := by
  simp only [area,Finset.mem_union,mem_rg]
  omega

theorem area_cons (J : Job d r D c) (i j : ℕ) :
    area J i (j+1) = area J i 1 ∪ area J (i+1) j := by
  rw [area,area,area,J.ptr_next,Nat.succ_mul j,one_mul,Nat.add_comm (j * _),rg_split (J.ptr i)]
  ext l
  simp only [Finset.mem_union]
  tauto

theorem area_fresh (J : Job d r D c) (i : ℕ) :
    freshWrites J.q J.a (J.ptr i) ⊆ area J i 1 := by
  intro l hl
  have hk := J.q.hk
  have bank (h : l ∈ ReverseRAM.bankWrites) : 20 ≤ l ∧ l ≤ 256 := by
    simp only [ReverseRAM.bankWrites, CenterRAM.callWrites, Finset.mem_union, CenterRAM.mem_writes,
      ScalarLoop.mem_writes, Finset.mem_insert, Finset.mem_singleton] at h
    omega
  by_cases h : l ∈ ReverseRAM.bankWrites
  · exact low_area (bank h).1 (bank h).2
  simp only [freshWrites,TapeRAM.tapeWrites,TapeRAM.descriptors,TapeRAM.writerRegs,
    EndLeaf.writes,EndLeaf.tailWrites,EndLeaf.regs,PickRow.joinedWrites,
    PickRow.mem_writes,PickTicket.mem_writes,ReverseRAM.writes,MatVec.mem_writes,
    area,one_mul,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,mem_rg,h,false_or] at hl ⊢
  omega

theorem area_before (b : J.Layout) {l : ℕ} (lo : J.dst ≤ l) (hi : l < J.ptr i) :
    l ∉ area J i j := by
  have := b.high
  have := b.tmp
  have := b.tape
  simp only [area,Finset.mem_union,mem_rg]
  omega

/-- Physical copies in the protected bank. The count in 100 is never changed. -/
structure Saved (J : Job d r D c) (j : ℕ) (m : Memory) : Prop where
  count : m 100 = (J.k : ℤ)
  left : m 101 = (j : ℤ)
  base : m 102 = (J.dst : ℤ)
  one : m 103 = 1
  src : m 104 = (J.a.src : ℤ)
  len : m 105 = (J.q.reader.count : ℤ)
  sums : m 106 = (J.a.sums : ℤ)
  children : m 107 = (J.q.xs.length : ℤ)
  tries : m 108 = ((J.q.base.leaf.p+2 : ℕ) : ℤ)
  rows : m 109 = (J.a.rows : ℤ)
  cut : m 110 = (c : ℤ)

theorem Saved.frame (a : Saved J j m) (fr : ∀ l, 100 ≤ l → l ≤ 110 → u l = m l) :
    Saved J j u := by
  constructor
  all_goals rw [fr _ (by decide) (by decide)]
  all_goals first | exact a.count | exact a.left | exact a.base | exact a.one | exact a.src
                  | exact a.len | exact a.sums | exact a.children | exact a.tries
                  | exact a.rows | exact a.cut

/-- A leaf, including the random writer and reverse call, misses both
the backup bank and the persistent reader descriptors. -/
theorem saved_cells (b : J.Layout)
    (fr : SameOutside (freshWrites J.q J.a (J.ptr i)) m u) {l : ℕ}
    (keep : (100 ≤ l ∧ l ≤ 110) ∨ l = 217 ∨ l = 248 ∨ l = 250 ∨ l = 252 ∨
      l = 254 ∨ l = 255) : u l = m l := by
  have src := b.first.reader.srcHigh
  have vec := b.first.reader.vecHigh
  have dst : 256 < J.ptr i := b.high.trans_le (Nat.le_add_right ..)
  have bank : l ∉ ReverseRAM.bankWrites := by
    simp only [ReverseRAM.bankWrites, CenterRAM.callWrites, Finset.mem_union, CenterRAM.mem_writes,
      ScalarLoop.mem_writes, Finset.mem_insert, Finset.mem_singleton]
    omega
  apply fr
  simp only [freshWrites,TapeRAM.tapeWrites,TapeRAM.descriptors,TapeRAM.writerRegs,
    EndLeaf.writes,EndLeaf.tailWrites,EndLeaf.regs,PickRow.joinedWrites,
    PickRow.mem_writes,PickTicket.mem_writes,ReverseRAM.writes,MatVec.mem_writes,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,mem_rg,bank,false_or]
  omega

/-- Fields still resident just after the shear product. -/
structure Fixed (J : Job d r D c) (m : Memory) : Prop where
  table : m 217 = (J.a.table : ℤ)
  dim : m 248 = ((15*d+r : ℕ) : ℤ)
  vec : m 250 = (J.a.vec : ℤ)
  qs : m 252 = (J.a.qs : ℤ)
  tail : WordsAt m 254 [ScalarBounds.tapeBound J.q.base.leaf.w J.q.base.leaf.p,J.q.base.leaf.p]
  mat : m 218 = (J.p : ℤ)
  sums : PickRow.Cumulative J.q.base.leaf.tab J.a.sums m
  records : WordsAt m J.a.table (J.q.xs.flatMap vw)
  rows : WordsAt m J.a.rows J.q.base.leaf.problem.rows
  pairs : WordsAt m J.a.qs J.q.base.leaf.problem.widths
  matrix : WordsAt m J.p (zm (Shear.T J.q.M J.q.J))

structure Ready (J : Job d r D c) (i j : ℕ) (m : Memory) : Prop where
  total : i+j = J.k
  saved : Saved J j m
  input : FreshInput J.q J.a J.p (J.ptr i) m

theorem Ready.after (a : Ready J i j m) (b : J.Layout)
    (fr : SameOutside (freshWrites J.q J.a (J.ptr i)) m u)
    {t : EndLeaf.Sample J.q}
    (out : EndLeaf.Output (J.q.withTape t) J.a J.p (J.ptr i) J.H J.Y u) :
    Saved J j u ∧ Fixed J u := by
  have ke := fun {l : ℕ} => saved_cells b fr (l := l)
  have rev := a.input.arrays.reverse
  have tail := a.input.arrays.tail
  simp only [wordsAt_cons,wordsAt_nil,and_true] at rev tail
  refine ⟨a.saved.frame (fun l hl hh => ke (.inl ⟨hl,hh⟩)),
    (ke (by decide)).trans a.input.arrays.tablePtr,(ke (by decide)).trans rev.1,
    (ke (by decide)).trans rev.2.2.1,(ke (by decide)).trans rev.2.2.2.2,?_,out.matPtr,
    out.shared.sums,out.shared.records,out.shared.rows,out.shared.widths,out.matrix⟩
  simp only [wordsAt_cons,wordsAt_nil,and_true]
  exact ⟨(ke (by decide)).trans tail.1,(ke (by decide)).trans tail.2⟩

theorem Fixed.frame (a : Fixed J m) (b : J.Layout) (fr : SameOutside nextSet m u) :
    Fixed J u := by
  have low (l : ℕ) (free : l ≠ 219 ∧ l ≠ 249 ∧ l ≠ 251 ∧ 215 ≤ l) : u l = m l := by
    apply fr
    simp only [nextSet, Finset.mem_union, Finset.mem_insert,Finset.mem_singleton,mem_rg]
    omega
  have keep {l : ℕ} (hi : 256 < l) (x : ℕ) := low (l+x) (by omega)
  have arr {l : ℕ} {xs : List ℤ} (hi : 256 < l) (w : WordsAt m l xs) :
      WordsAt u l xs := fun x => (keep hi _).trans (w x)
  refine ⟨(low _ (by decide)).trans a.table,(low _ (by decide)).trans a.dim,
    (low _ (by decide)).trans a.vec,(low _ (by decide)).trans a.qs,?_,
    (low _ (by decide)).trans a.mat, fun x => (keep b.first.reader.sumsHigh _).trans (a.sums x),
    arr b.first.reader.tableHigh a.records,arr b.first.reader.rowsHigh a.rows,
    arr b.first.reader.qsHigh a.pairs,arr b.first.matrixHigh a.matrix⟩
  exact fun x => (low _ (by omega)).trans (a.tail x)

#print axioms area_fresh
#print axioms saved_cells
#print axioms Ready.after

end CVPRelease.LeafBatch
