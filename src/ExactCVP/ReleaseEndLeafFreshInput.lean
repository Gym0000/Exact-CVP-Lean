import ExactCVP.ReleaseEndLeafPlaced

/-! # A fresh original tape, written in place before the leaf -/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Prepared Bases)

variable {d r D k : ℕ}

/-- Apart from its tape, the same data as a prepared reader. -/
structure Request (d r D k : ℕ) where
  A : Spec.Basis D (15*d+r)
  hk : k ≤ 15*d+r
  t : Fin D → ℚ
  Q : ℚ
  nOrig : ℕ
  i : ℕ
  J : ℕ
  xs : List (Fin (15*d+r-k) → ℤ)
  pos : 0 < xs.length
  M : Maps (15*d) r

def Request.reader (q : Request d r D k) := SeriesRows.prepare q.A q.hk q.t q.Q q.nOrig q.i q.J q.xs
def Request.withTape (q : Request d r D k) (t : Scalar.Tape q.reader.count) : Prepared d r D k :=
  ⟨q.A,q.hk,q.t,q.Q,q.nOrig,q.i,q.J,q.xs,q.pos,q.M,t⟩

/-- Used only to index the sample-independent layout, widths and arrays.
No constant tape is installed or assumed in the physical memory. -/
def Request.base (q : Request d r D k) := q.withTape (fun _ => false)

def freshText : Text := .seq TapeRAM.tapeText text
theorem fresh_size : (lowered freshText).size = 539 := rfl

/-- The tape writer has its own separate high destination, disjoint from
the cumulative array, records, chart rows, variance pairs and shear. -/
structure FreshLayout (q : Request d r D k) (a : Bases) (p dst : ℕ) : Prop
    extends Layout q.base a p dst where
  sums : Disjoint (rg a.src q.reader.count) (rg a.sums q.xs.length)
  records : Disjoint (rg a.src q.reader.count) (rg a.table (q.xs.length*(15*d+r-k)))
  rows : Disjoint (rg a.src q.reader.count) (rg a.rows (k*(2+2*(15*d+r))))
  pairs : Disjoint (rg a.src q.reader.count) (rg a.qs (2*k))
  matrix : Disjoint (rg a.src q.reader.count) (rg p ((15*d+r)*(15*d+r)))

/-- The same seven persistent reverse descriptors and five picker words
as in PickRow, plus the tape writer's base and length in 200 and 201. -/
structure FreshInput (q : Request d r D k) (a : Bases) (p dst : ℕ) (m : Memory) : Prop where
  draw : TapeRAM.Args m a.src q.reader.count
  arrays : PickRow.Arrays q.base.leaf a m
  matrix : WordsAt m p (zm (Shear.T q.M q.J))
  matPtr : m 218 = (p : ℤ)
  destPtr : m 219 = (dst : ℤ)

variable {q : Request d r D k} {a : Bases} {p dst : ℕ} {m u : Memory} {s : State}
    {P : Program} {W : Window}

theorem FreshLayout.sample (b : FreshLayout q a p dst) (t : Scalar.Tape q.reader.count) :
    Layout (q.withTape t) a p dst :=
  ⟨b.reader,b.output,b.matrixHigh,b.matrixTmp,b.matrixOut,b.tmpOut⟩

theorem FreshInput.frame (h : FreshInput q a p dst m) (b : FreshLayout q a p dst)
    (fr : SameOutside (TapeRAM.tapeWrites a.src q.reader.count) m u) :
    FreshInput q a p dst u := by
  have high := b.reader.srcHigh
  have low (j : ℕ) (lo : 200 ≤ j) (hi : j < 256) (ne : j ≠ 206) (nf : j ≠ 208) :
      u j = m j := by
    apply fr
    simp only [TapeRAM.tapeWrites,TapeRAM.descriptors,TapeRAM.writerRegs,Finset.mem_union,
      Finset.mem_insert,Finset.mem_singleton,mem_rg]
    omega
  have keep {addr len j : ℕ} (pos : 256 < addr)
      (sep : Disjoint (rg a.src q.reader.count) (rg addr len)) (hj : j < len) :
      u (addr+j) = m (addr+j) := by
    have away : addr+j ∉ rg a.src q.reader.count :=
      Finset.disjoint_right.mp sep (mem_rg.mpr ⟨by omega,by omega⟩)
    apply fr
    simp only [TapeRAM.tapeWrites,TapeRAM.descriptors,TapeRAM.writerRegs,Finset.mem_union,
      Finset.mem_insert,Finset.mem_singleton,away,or_false]
    omega
  have header {addr : ℕ} {xs : List ℤ} (lo : 210 ≤ addr) (hi : addr+xs.length ≤ 256)
      (data : WordsAt m addr xs) : WordsAt u addr xs :=
    fun j => (low _ (by omega) (by omega) (by omega) (by omega)).trans (data j)
  have regs (l : ℕ) (lo : 210 ≤ l) (hi : l < 256) :=
    low l (by omega) hi (by omega) (by omega)
  refine ⟨⟨(low 200 (by decide) (by decide) (by decide) (by decide)).trans h.draw.base,
    (low 201 (by decide) (by decide) (by decide) (by decide)).trans h.draw.len⟩,
    ⟨header (by decide) (by simp) h.arrays.pick,
      (regs 217 (by decide) (by decide)).trans h.arrays.tablePtr,
      header (by decide) (by simp) h.arrays.reverse, header (by decide) (by simp) h.arrays.tail,
      fun i => (keep b.reader.sumsHigh b.sums i.isLt).trans (h.arrays.sums i),?_,?_,?_⟩,?_,
    (regs 218 (by decide) (by decide)).trans h.matPtr,
    (regs 219 (by decide) (by decide)).trans h.destPtr⟩
  · exact fun j => (keep b.reader.tableHigh b.records (j.isLt.trans_eq
      (PickRow.flat_length q.xs))).trans (h.arrays.records j)
  · exact fun j => (keep b.reader.rowsHigh b.rows (j.isLt.trans_eq
      q.base.leaf.problem.rows_length)).trans (h.arrays.rows j)
  · exact fun j => (keep b.reader.qsHigh b.pairs (j.isLt.trans_eq
      q.base.leaf.problem.widths_length)).trans (h.arrays.pairs j)
  · exact fun j => (keep b.matrixHigh b.matrix (j.isLt.trans_eq
      (ShearRAM.matrix_length _))).trans (h.matrix j)

/-- The realized tags and the old read-only cells supply the exact
prepared input. The variance and chart arrays do not depend on the draw. -/
theorem FreshInput.ready (h : FreshInput q a p dst s.mem) (b : FreshLayout q a p dst)
    (draw : TapeRAM.TapeRun W P s a.src q.reader.count) (t : Scalar.Tape q.reader.count) :
    Input (q.withTape t) a p dst (TapeRAM.tapeOut s t).mem := by
  have r := h.frame b (draw.call.frame (TapeRAM.tapeLaw_mem t))
  exact ⟨⟨r.arrays.pick,r.arrays.tablePtr,r.arrays.reverse,r.arrays.tail,r.arrays.sums,
    r.arrays.records,r.arrays.rows,r.arrays.pairs⟩,draw.tagged t,r.matrix,r.matPtr,r.destPtr⟩

#print axioms Request.reader
#print axioms Request.withTape
#print axioms freshText
#print axioms FreshLayout.sample
#print axioms FreshInput.frame
#print axioms FreshInput.ready

end CVPRelease.EndLeaf
