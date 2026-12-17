import ExactCVP.ReleaseLeafBatchIndex

/-! Every cumulative weight, record, chart row, variance pair and shear entry stays resident. -/

namespace CVPRelease.LeafBatch

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open PickRow (Bases)
open EndLeaf (Request FreshLayout FreshInput FreshExecution freshWrites freshText)
open CVPRelease.Flow (Segment Exit)

variable {d r D c : ℕ}
variable {J : Job d r D c} {m u v : Memory} {i j : ℕ} {s z : State} {P : Program}

open CVP.BinaryFiber CVPBase RationalChart

/-- Contents of the five persistent high arrays. In particular, sums
are the inclusive cumulative masses for the actual series table. -/
structure Sources (J : Job d r D c) (m : Memory) : Prop where
  sums : PickRow.Cumulative J.q.base.leaf.tab J.a.sums m
  records : WordsAt m J.a.table (J.q.xs.flatMap vw)
  rows : WordsAt m J.a.rows J.q.base.leaf.problem.rows
  pairs : WordsAt m J.a.qs J.q.base.leaf.problem.widths
  matrix : WordsAt m J.p (zm (Shear.T J.q.M J.q.J))

theorem Job.Input.sources (h : J.Input m) : Sources J m :=
  ⟨h.leaf.arrays.sums,h.leaf.arrays.records,h.leaf.arrays.rows,h.leaf.arrays.pairs,h.leaf.matrix⟩

theorem Sources.frame (a : Sources J m) (b : J.Layout) (fr : SameOutside (area J i j) m u) :
    Sources J u := by
  have keep {base len : ℕ} (high : 256 < base) (low : base+len ≤ J.dst)
      (tape : Disjoint (rg J.a.src J.q.reader.count) (rg base len))
      (tmp : Disjoint (rg J.a.vec (15*d+r)) (rg base len))
      {l : ℕ} (hl : l < len) : u (base+l) = m (base+l) := by
    have member : base+l ∈ rg base len := mem_rg.mpr ⟨by omega,by omega⟩
    have out : J.dst ≤ J.ptr i := Nat.le_add_right ..
    have t := Finset.disjoint_right.mp tape member
    have v := Finset.disjoint_right.mp tmp member
    apply fr
    simp only [area,Finset.mem_union,mem_rg] at t v ⊢
    omega
  have r := b.first.reader
  refine ⟨fun l => (keep r.sumsHigh b.sums b.first.sums r.sumsApart l.isLt).trans (a.sums l),
    fun l => ?_,fun l => ?_,fun l => ?_,fun l => ?_⟩
  · exact (keep r.tableHigh b.records b.first.records r.tableApart
      (l.isLt.trans_eq (PickRow.flat_length J.q.xs))).trans (a.records l)
  · exact (keep r.rowsHigh b.rows b.first.rows r.rowsApart
      (l.isLt.trans_eq J.q.base.leaf.problem.rows_length)).trans (a.rows l)
  · exact (keep r.qsHigh b.pairs b.first.pairs r.qsApart
      (l.isLt.trans_eq J.q.base.leaf.problem.widths_length)).trans (a.pairs l)
  · exact (keep b.first.matrixHigh b.matrix b.first.matrix b.first.matrixTmp
      (l.isLt.trans_eq (ShearRAM.matrix_length _))).trans (a.matrix l)

/-- The entire compiler slot, volatile low registers, backup bank,
tape, temporary vector and all output slots may be changed before entry.
The argument in 100 and the fresh ABI are excluded. -/
def scratch (J : Job d r D c) :=
  (rg 20 80 ∪ rg 101 99 ∪ rg 202 8 ∪ rg 215 2 ∪ rg 220 28 ∪ {253,256}) ∪
    rg J.a.src J.q.reader.count ∪ rg J.a.vec (15*d+r) ∪ rg J.dst (J.k*(15*d+r))

theorem Job.Input.dirty (a : J.Input m) (b : J.Layout) (fr : SameOutside (scratch J) m u) :
    J.Input u := by
  have sub : scratch J ⊆ area J 0 J.k := by
    intro l hl
    simp only [scratch,area,J.ptr_zero,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      mem_rg] at hl ⊢
    omega
  have src := a.sources.frame b (fr.mono sub)
  have keep (l : ℕ) (reg : l = 100 ∨ 200 ≤ l ∧ l ≤ 201 ∨ 210 ≤ l ∧ l ≤ 214 ∨
      217 ≤ l ∧ l ≤ 219 ∨ 248 ≤ l ∧ l ≤ 252 ∨ 254 ≤ l ∧ l ≤ 255) : u l = m l := by
    apply fr
    have := b.high
    have := b.first.reader.srcHigh
    have := b.first.reader.vecHigh
    simp only [scratch,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,mem_rg]
    omega
  have old := a.leaf
  refine ⟨(keep _ (by decide)).trans a.count,⟨(keep _ (by decide)).trans old.draw.base,
    (keep _ (by decide)).trans old.draw.len⟩,⟨?_,(keep _ (by decide)).trans old.arrays.tablePtr,
    ?_,?_,src.sums,src.records,src.rows,src.pairs⟩,src.matrix,(keep _ (by decide)).trans old.matPtr,
    (keep _ (by decide)).trans old.destPtr⟩
  · intro l
    have lt : l.val < 5 := l.isLt
    exact (keep _ (by omega)).trans (old.arrays.pick l)
  · intro l
    have lt : l.val < 5 := l.isLt
    exact (keep _ (by omega)).trans (old.arrays.reverse l)
  · intro l
    have lt : l.val < 2 := l.isLt
    exact (keep _ (by omega)).trans (old.arrays.tail l)

variable {x : Exit (List (Row (15*d+r)))}

/-- Same-run accounting, including the fair bits, all direct copies,
the loop controls, and the final loads. The caller's peak is arbitrary. -/
structure Accounting (J : Job d r D c) (P : Program) (s : State)
    (x : Exit (List (Row (15*d+r)))) : Prop where
  physical : x.state ∈ (run P x.ticks s).support
  ticks : x.ticks ≤ (J.k+1) * (tickFactor * J.R^5)
  clock : x.state.time ≤ s.time + (J.k+1) * (timeFactor * J.R^21)
  exactCost : ∃ states ops,
    Trace P J.pc J.limit (area J 0 J.k) s x.state x.ticks states ops ∧
    let fee := ∑ i ∈ Finset.range x.ticks, instructionCost (states i).mem (ops i)
    x.state.time = s.time + fee ∧ fee ≤ J.fullTime ∧
    x.state.peak = max s.peak ((Finset.range x.ticks).sup fun i => space (states (i+1)).mem) ∧
    ∀ j ≤ x.ticks, states j ∈ (run P j s).support ∧
      SameOutside (area J 0 J.k) s.mem (states j).mem ∧ Sources J (states j).mem ∧
      (states j).time ≤ s.time+J.fullTime ∧
      (states j).peak ≤ TapeRAM.baseline s+2*J.fullTime ∧
      space (states j).mem ≤ TapeRAM.baseline s+2*J.fullTime

theorem Execution.accounting {μ : PMF (Exit (List (Row (15*d+r))))}
    (a : Execution J P s μ) (b : J.Layout) (h : J.Input s.mem) (hx : x ∈ μ.support) :
    Accounting J P s x := by
  have e := a.ends _ hx
  obtain ⟨states,ops,tr⟩ := e.route.trace
  obtain ⟨fee,bound,peak⟩ := tr.fees e.clock
  obtain ⟨_,_,ticks,time⟩ := J.polynomial
  refine ⟨a.segment.physical _ hx,(a.segment.bounded _ hx).trans ticks,
    e.clock.trans (Nat.add_le_add_left time _),states,ops,tr,fee,bound,peak,?_⟩
  intro j hj
  obtain ⟨path,fr,rest⟩ := tr.during e.clock hj
  exact ⟨path,fr,h.sources.frame b fr,rest⟩

/-- The new instructions around each call use only direct registers.
In particular, no child array is walked to reconstruct a descriptor. -/
theorem adapters (m : Memory) :
    Edge.Observed (block saveOps) m (List.replicate 10 none) ∧
    Edge.Observed (block nextOps) m (List.replicate 11 none) :=
  ⟨Edge.Observed.ops saveOps (by simp [saveOps,Named.Op.lower]) rfl,
   Edge.Observed.ops nextOps (by simp [nextOps,Named.Op.lower]) rfl⟩

#print axioms Job.Input.dirty
#print axioms adapters
#print axioms Sources.frame
#print axioms Execution.accounting

end CVPRelease.LeafBatch
