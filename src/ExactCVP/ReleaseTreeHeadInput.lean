import ExactCVP.ReleaseTreeHeadCode

/-! # The caller's register bank and data preceding the matrix allocation -/

namespace CVPRelease.TreeHead

open LinftySVP.Algorithm (Memory State Program bits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open EndLeaf (Request)

open RationalChart CVPBase

/-- Values of the forest counters and pointers. The matrix dimensions
are carried by the type of the reader. -/
structure Args where
  j : ℕ
  k : ℕ
  p : ℕ
  cap : ℕ
  used : ℕ
  concat : ℕ
  remaining : ℕ
  sums : ℕ
  table : ℕ
  rows : ℕ
  qs : ℕ

variable {d r D c : ℕ} {a : Args} {q : Request d r D c} {M : Maps (15*d) r}
    {m u v : Memory} {P : Program} {s t z : State}

def Args.draw (a : Args) (d r : ℕ) : MatrixDraw.Params := ⟨d,r,a.j,a.p⟩

def Args.bases (a : Args) (d r : ℕ) : LeafPorts.Bases :=
  ⟨a.sums,a.table,a.rows,a.qs,(a.draw d r).square,(a.draw d r).next⟩

/-- Only the map field is specialized at the random exit. -/
def keyed (q : Request d r D c) (M : Maps (15*d) r) : Request d r D c :=
  {q with M := M}

/-- The categorical table, total, stride, reader and number of random
bits have no dependence on the old or newly drawn key. -/
theorem shared (q : Request d r D c) (M : Maps (15*d) r) :
    (keyed q M).base.leaf.tab = q.base.leaf.tab ∧
    LeafPorts.cumulative (keyed q M) = LeafPorts.cumulative q ∧
    LeafPorts.mass (keyed q M) = LeafPorts.mass q ∧
    LeafPorts.stride (keyed q M) = LeafPorts.stride q ∧
    (keyed q M).reader = q.reader ∧ (keyed q M).reader.count = q.reader.count :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem pairs_eq (q : Request d r D c) (M : Maps (15*d) r) :
    (keyed q M).base.leaf.problem.widths = q.base.leaf.problem.widths := by
  have e : (keyed q M).base.leaf.problem.q = q.base.leaf.problem.q := by
    change levelWidthSq q.A M q.J q.hk q.base.variance =
      levelWidthSq q.A q.M q.J q.hk q.base.variance
    funext i
    rw [levelWidthSq_eq,levelWidthSq_eq,Shear.T_diag,Shear.T_diag]
  rw [ReverseRAM.Problem.widths,ReverseRAM.Problem.widths,e]

structure Header (a : Args) (d r : ℕ) (m : Memory) : Prop where
  draw : MatrixDraw.Input (a.draw d r) m
  count : m 103 = a.k
  cap : m 116 = a.cap
  used : m 117 = a.used
  concat : m 118 = a.concat
  remaining : m 119 = a.remaining

def fromForest (x : ForestArgs.Args) (sums table rows qs : ℕ) : Args :=
  ⟨x.j,x.arrivals,x.frontier,x.cap,0,x.f,x.reps,sums,table,rows,qs⟩

theorem forest_header {x : ForestArgs.Args} (h : ForestArgs.Header x m)
    (sums table rows qs : ℕ) : Header (fromForest x sums table rows qs) x.d x.tail m :=
  ⟨⟨h.split,h.suffix,h.inner,h.free⟩,h.records,h.limit,h.used,h.base,h.remaining⟩

structure Durable (a : Args) (q : Request d r D c) (m : Memory) : Prop where
  children : m 150 = (q.xs.length : ℤ)
  sums : m 151 = a.sums
  table : m 152 = a.table
  rank : m 153 = ((15*d+r : ℕ) : ℤ)
  orig : m 154 = q.nOrig
  rows : m 155 = a.rows
  cut : m 156 = (c : ℤ)
  pairs : m 157 = a.qs
  stride : m 158 = (LeafPorts.stride q : ℤ)

structure Saved (a : Args) (d r : ℕ) (m : Memory) : Prop where
  dim : m 160 = d
  cols : m 161 = r
  level : m 162 = a.j
  cap : m 164 = a.cap
  used : m 165 = a.used
  concat : m 166 = a.concat
  remaining : m 167 = a.remaining

theorem Saved.keep (h : Saved a d r m)
    (eq : ∀ i, 160 ≤ i → i ≤ 167 → i ≠ 163 → u i = m i) : Saved a d r u := by
  constructor
  all_goals rw [eq _ (by decide) (by decide) (by decide)]
  exact h.dim
  exact h.cols
  exact h.level
  exact h.cap
  exact h.used
  exact h.concat
  exact h.remaining

theorem Durable.keep (h : Durable a q m)
    (eq : ∀ i, 150 ≤ i → i ≤ 158 → u i = m i) : Durable a q u := by
  constructor
  all_goals rw [eq _ (by decide) (by decide)]
  exact h.children
  exact h.sums
  exact h.table
  exact h.rank
  exact h.orig
  exact h.rows
  exact h.cut
  exact h.pairs
  exact h.stride

structure Valid (a : Args) (q : Request d r D c) : Prop where
  level : q.J = a.j+1
  full : LinearIndependent ℚ q.A.col
  positive : 0 < q.Q
  original : 0 < q.nOrig

/-- These bounds allow overlapping read-only sources. -/
structure Fit (a : Args) (q : Request d r D c) : Prop where
  high : 265 ≤ a.p
  sumsHigh : 256 < a.sums
  tableHigh : 256 < a.table
  rowsHigh : 256 < a.rows
  qsHigh : 256 < a.qs
  sums : a.sums + q.xs.length ≤ a.p
  records : a.table + q.xs.length * (15*d+r-c) ≤ a.p
  rows : a.rows ≤ a.p
  pairs : a.qs + 2*c ≤ a.p

/-- None of the entry fields describe a tape, matrix, or clean cell. -/
structure Entry (a : Args) (q : Request d r D c) (m : Memory) : Prop where
  header : Header a d r m
  regs : Durable a q m
  fit : Fit a q
  valid : Valid a q
  sums : WordsAt m a.sums (LeafPorts.cumulative q)
  records : WordsAt m a.table (q.xs.flatMap vw)
  pairs : WordsAt m a.qs q.base.leaf.problem.widths

theorem matrix_end (a : Args) (d r : ℕ) :
    (a.draw d r).square + (15*d+r)*(15*d+r) ≤ (a.draw d r).next :=
  (Nat.le_add_right (a.draw d r).diag (15*d+r)).trans (Nat.le_add_right ..)

theorem Fit.layout (b : Fit a q) (M : Maps (15*d) r) {rows free : ℕ}
    (hiRows : 256 < rows) (fits : rows + c * (2+2*(15*d+r)) ≤ free)
    (top : (a.draw d r).next ≤ free) :
    LeafPorts.Layout (keyed q M) ⟨a.sums,a.table,rows,a.qs,(a.draw d r).square,free⟩ := by
  let x := a.draw d r
  have hi : 265 ≤ x.p := b.high
  have h₁ : x.p ≤ x.square := Nat.le_add_right ..
  have h₂ : x.square + x.n*x.n ≤ free := (matrix_end a d r).trans top
  have grow : a.p ≤ free := h₁.trans ((Nat.le_add_right ..).trans h₂)
  exact ⟨show 257 < free from (lt_of_lt_of_le (by decide) b.high).trans_le grow,
    b.sumsHigh,b.tableHigh,hiRows,b.qsHigh,
    show 256 < x.square from (lt_of_lt_of_le (by decide) hi).trans_le h₁,
    b.sums.trans grow,b.records.trans grow,fits,b.pairs.trans grow,h₂⟩

/-- A memory agreement covering the old high data, including all
reserved concatenation slots. -/
def Earlier (a : Args) (m u : Memory) := ∀ i, 256 < i → i < a.p → u i = m i

theorem Earlier.words {base len : ℕ} {xs : List ℤ} (h : Earlier a m u)
    (hi : 256 < base) (lo : base+len ≤ a.p) (e : xs.length = len)
    (v : WordsAt m base xs) : WordsAt u base xs := by
  intro i
  have := i.isLt.trans_eq e
  exact (h _ (by omega) (by omega)).trans (v i)

theorem Entry.arrays {base free : ℕ} (h : Entry a q m) (fr : Earlier a m u)
    (rows : WordsAt u base (keyed q M).base.leaf.problem.rows)
    (draw : MatrixDraw.Resident (a.draw d r) M u) :
    LeafPorts.Arrays (keyed q M) ⟨a.sums,a.table,base,a.qs,(a.draw d r).square,free⟩ u := by
  have b := h.fit
  have pairs := fr.words b.qsHigh b.pairs q.base.leaf.problem.widths_length h.pairs
  have sums := fr.words b.sumsHigh b.sums List.length_ofFn h.sums
  have recs := fr.words b.tableHigh b.records (PickRow.flat_length q.xs) h.records
  refine ⟨⟨(PickRow.cumulative_iff q.base.leaf.tab).mpr (CenterRAM.coord_fields.mp sums),recs⟩,rows,?_,?_⟩
  · rw [pairs_eq]
    exact pairs
  · change WordsAt u (a.draw d r).square (zm (Shear.T M q.J))
    rw [h.valid.level]
    exact Edge.tableAt_iff_words.mp draw.matrix

#print axioms shared
#print axioms pairs_eq
#print axioms forest_header
#print axioms Fit.layout
#print axioms Entry.arrays

end CVPRelease.TreeHead
