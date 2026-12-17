import ExactCVP.ReleasePickRowPath

/-! The actual integer series table and the resident reverse descriptor. -/

namespace CVPRelease.PickRow

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open CenterBits
open ScalarBounds (tapeBound)
open IntegerReverse (tapeBits)

/-- Logical arguments of one nonempty leaf. The shared lists have one
record per child, including duplicate rows and zero-weight entries. -/
structure Leaf (d r D k : ℕ) where
  A : Spec.Basis D (15*d+r)
  M : Maps (15*d) r
  J : ℕ
  hk : k ≤ 15*d+r
  t : Fin D → ℚ
  V : ℚ
  nOrig : ℕ
  xs : List (Fin (15*d+r-k) → ℤ)
  pos : 0 < xs.length
  tape : Scalar.Tape (ReverseRAM.seriesLength A hk t xs pos V nOrig J)

variable {d r D k H Y : ℕ} {a : Bases} {W : Window} {m u : Memory} {x : Leaf d r D k}

namespace Leaf
variable (x : Leaf d r D k)

def p := Nat.pow x.nOrig 3
def w := RationalReader.width x.A x.hk x.J x.V
def tab := ReverseRAM.seriesTable x.A x.t x.xs x.pos x.V x.nOrig
def last := tapeBits k x.w x.p
def batch : Batch (15*d+r) k x.p x.last := ⟨x.xs,x.pos,x.tab,x.tape⟩
def problem : ReverseRAM.Problem d r D k x.w x.p :=
  ReverseRAM.seriesPart x.A x.hk x.t x.xs x.pos x.V x.nOrig x.J x.M x.tape
def reverse (a : Bases) := a.reverse x.batch.first
def length := x.batch.first + x.last
def cost := budget (15*d+r) k x.p x.xs.length (Suffix.total x.tab)

theorem table_eq :
    x.tab = IntegerTable.build (RationalReader.score x.A x.t x.xs.get) x.pos x.V
      (ScalarBounds.bits x.xs.length + x.p + 3) := rfl

theorem first_eq : x.batch.first = (x.nOrig^3 + 2) * Nat.clog 2 (Suffix.total x.tab) := rfl

theorem reverse_eq (a : Bases) :
    (x.reverse a).src = a.src + (x.nOrig^3 + 2) * Nat.clog 2 (Suffix.total x.tab) := rfl

theorem index_eq :
    x.batch.index = Suffix.drawIndex x.tab ⟨0,x.pos⟩
      (r := x.p+2) (Scalar.front x.batch.first x.last x.tape) := rfl

theorem suffix_eq : x.problem.y = x.xs.get x.batch.index := rfl

theorem tape_eq : x.problem.tape = Scalar.back x.batch.first x.last x.tape := rfl

theorem positive (hv : 0 < x.V) : 0 < Suffix.total x.tab :=
  IntegerTable.total_pos _ x.pos _ _ hv

theorem size_bounds (hv : 0 < x.V) :
    (Suffix.total x.tab).size ≤ 2*x.xs.length.size + x.p + 4 ∧
    Nat.clog 2 (Suffix.total x.tab) ≤ 2*x.xs.length.size + x.p + 3 := by
  have le := (Nat.size_le.mp (le_refl x.xs.length.size)).le
  rw [table_eq, ScalarBounds.bits_eq_size]
  constructor
  · exact (IntegerTable.total_size _ _ _ _ hv le).2.trans (by omega)
  · exact (IntegerTable.ticket_width _ _ _ _ hv le).2.trans (by omega)

/-- A field bound for each input record suffices for every possible draw.
The machine does not evaluate this predicate. -/
def Small (Y : ℕ) : Prop := ∀ i j, (x.xs.get i j).natAbs.size ≤ Y

theorem prefix_bounds (hv : 0 < x.V) (hy : x.Small Y)
    (wide : Y + 2*ScalarBounds.bits x.xs.length + x.p + 4 ≤ W.width) : Bounds W x.batch := by
  rw [ScalarBounds.bits_eq_size] at wide
  refine ⟨x.positive hv, (x.size_bounds hv).1.trans (by omega),
    (Setup.size_self _).trans (by omega), fun j => ?_⟩
  exact PickTicket.data_nat ((hy x.batch.index j).trans (by omega))

theorem reverse_bounds (hp : 1 ≤ x.p) (hy : x.Small Y)
    (fields : Fields (levelMatrix x.A x.M x.J) x.hk x.t (levelWidthSq x.A x.M x.J x.hk x.V) H) :
    ReverseRAM.Bounds x.problem H Y :=
  ReverseRAM.shared_width le_rfl fields (hy x.batch.index) hp

end Leaf

/-- High arrays can occur in any order. Only the eventual output must be
separate from the five read-only regions. No restriction is placed on
the initial vector or on register 253. -/
structure Separate (a : Bases) (n k N length : ℕ) : Prop where
  sumsHigh : 256 < a.sums
  tableHigh : 256 < a.table
  srcHigh : 257 < a.src
  vecHigh : 256 < a.vec
  rowsHigh : 256 < a.rows
  qsHigh : 256 < a.qs
  sumsApart : Disjoint (rg a.vec n) (rg a.sums N)
  tableApart : Disjoint (rg a.vec n) (rg a.table (N*(n-k)))
  tapeApart : Disjoint (rg a.vec n) (rg a.src length)
  rowsApart : Disjoint (rg a.vec n) (rg a.rows (k*(2+2*n)))
  qsApart : Disjoint (rg a.vec n) (rg a.qs (2*k))

def high (a : Bases) (n k N length : ℕ) :=
  max (max (a.sums+N) (a.table+N*(n-k))) (max (a.src+length)
    (max (a.vec+n) (max (a.rows+k*(2+2*n)) (a.qs+2*k))))

def window (a : Bases) (n k N length data : ℕ) : Window :=
  ⟨258, high a n k N length, data, Nat.le_refl _⟩

abbrev Separated (x : Leaf d r D k) (a : Bases) :=
  Separate a (15*d+r) k x.xs.length x.length

def Leaf.window (x : Leaf d r D k) (a : Bases) (data : ℕ) :=
  PickRow.window a (15*d+r) k x.xs.length x.length data

def prefixWidth (N p Y : ℕ) := Y + 2*ScalarBounds.bits N + p + 4
def joinedWidth (n N p H Y : ℕ) := max (prefixWidth N p Y) (ReverseRAM.width n H Y p)

theorem suffix_subset (vec n k : ℕ) : rg (vec+k) (n-k) ⊆ rg vec n := by
  intro i hi
  rw [mem_rg] at hi ⊢
  omega

theorem prefix_layout (b : Separated x a) (data : ℕ) :
    Layout (x.window a data) a (15*d+r) k x.xs.length (x.batch.first+x.last) := by
  have sub := suffix_subset a.vec (15*d+r) k
  refine ⟨⟨x.hk, b.tableHigh, b.vecHigh, ?_, ?_, ?_, b.tableApart.mono_left sub⟩,
    b.sumsHigh, lt_trans (by decide) b.srcHigh, ?_, ?_, b.sumsApart.mono_left sub,
    b.tapeApart.mono_left sub⟩
  all_goals simp only [Leaf.window, window, high, Leaf.length]; omega

theorem reverse_layout (b : Separated x a) {data : ℕ} (wide : ReverseRAM.width (15*d+r) H Y x.p ≤ data) :
    ReverseRAM.Layout (x.window a data) (x.reverse a) (15*d+r) k x.w x.p H Y := by
  have sub : rg a.vec k ⊆ rg a.vec (15*d+r) := by
    intro i hi
    have := x.hk
    rw [mem_rg] at hi ⊢
    omega
  have tape : rg (a.src+x.batch.first) x.last ⊆ rg a.src x.length := by
    intro i hi
    rw [mem_rg] at hi ⊢
    unfold Leaf.length
    omega
  refine ⟨⟨b.rowsHigh, b.vecHigh, b.qsHigh, b.srcHigh.trans_le (Nat.le_add_right ..),
    b.rowsApart.mono_left sub, b.qsApart.mono_left sub, b.tapeApart.mono sub tape⟩,
    ?_, ?_, ?_, ?_, wide⟩
  all_goals simp only [Leaf.window, window, high, Leaf.reverse, Bases.reverse, Leaf.length, Leaf.last]; omega

end CVPRelease.PickRow
