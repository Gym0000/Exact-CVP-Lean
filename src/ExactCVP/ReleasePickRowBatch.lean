import ExactCVP.ReleasePickRowMeter

/-! Resident data for a shared table and one full flat tape. -/

namespace CVPRelease.PickRow

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- The original tape starts at src. The reverse call gets a displaced base. -/
structure Bases where
  sums : ℕ
  table : ℕ
  src : ℕ
  vec : ℕ
  rows : ℕ
  qs : ℕ

def Bases.reverse (a : Bases) (first : ℕ) : ReverseRAM.Bases :=
  ⟨a.rows, a.vec, a.qs, a.src + first⟩

/-- The row list and inclusive sums are shared. Only the full tape is
specific to a draw. No selected row or split tape is a parameter. -/
structure Batch (n k p last : ℕ) where
  xs : List (Fin (n-k) → ℤ)
  pos : 0 < xs.length
  tab : Suffix.Table xs.length
  tape : Scalar.Tape (Suffix.tapeBits tab (p+2) + last)

variable {n k p last N length Y : ℕ} {W : Window} {a : Bases} {m u : Memory}
    {x : Batch n k p last}

namespace Batch
variable (x : Batch n k p last)

def first := Suffix.tapeBits x.tab (p+2)
def front : Suffix.Tape x.tab (p+2) := Scalar.front x.first last x.tape
def back : Scalar.Tape last := Scalar.back x.first last x.tape
def fallback : Fin x.xs.length := ⟨0, x.pos⟩
def index := Suffix.drawIndex x.tab x.fallback x.front
def selected := x.xs.get x.index
def failure := (Suffix.attempt x.tab x.front).isNone
def ticks := pickerTicks (Suffix.lookup x.tab) x.front +
  (splitTicks (Suffix.total x.tab) + copyTicks (n-k))
def reads (a : Bases) :=
  pickerReads a.sums a.src (Suffix.lookup x.tab) x.front ++
    rowReads (rowBase a.table (n-k) x.index) x.selected (n-k) le_rfl

theorem ticks_eq : x.ticks = PickTicket.ticks (Suffix.lookup x.tab) x.front +
    (splitTicks (Suffix.total x.tab) + copyTicks (n-k)) :=
  congrArg (· + _) (pickerTicks_eq (Suffix.lookup x.tab) x.front)

theorem reads_eq (a : Bases) : x.reads a =
    PickTicket.reads a.sums a.src (Suffix.lookup x.tab) x.front ++
      rowReads (rowBase a.table (n-k) x.index) x.selected (n-k) le_rfl :=
  congrArg (· ++ _) (pickerReads_eq a.sums a.src (Suffix.lookup x.tab) x.front)

/-- The status and the index come from the very same bounded draw. -/
theorem status :
    IntegerTable.drawStatus x.tab x.fallback Fin.val x.front = (x.failure, x.index.val) :=
  IntegerTable.drawStatus_eq ..

theorem fallback_of_failure (bad : x.failure = true) : x.index = x.fallback := by
  apply Fin.ext
  have h := IntegerTable.drawStatus_fallback x.tab x.fallback Fin.val x.front
    (by rw [x.status, bad])
  rw [x.status] at h
  exact (Prod.mk.inj h).2

theorem reads_bound (a : Bases) :
    (x.reads a).length ≤ 1 + x.first + (Nat.log 2 x.xs.length + 1) + (n-k) := by
  rw [reads_eq, List.length_append]
  apply Nat.add_le_add (PickTicket.reads_length ..)
  rw [← List.length_map (f := Prod.fst), rowReads_addresses, List.length_reverse, List.length_range']

end Batch

/-- A caller can exclude just the writable suffix from the read-only data. -/
structure Layout (W : Window) (a : Bases) (n k N length : ℕ) : Prop
    extends CopyLayout W a.table a.vec n k N where
  sumsHigh : 256 < a.sums
  srcHigh : 256 < a.src
  sumsEnd : a.sums + N ≤ W.hi
  tapeEnd : a.src + length ≤ W.hi
  sumsApart : Disjoint (rg (a.vec+k) (n-k)) (rg a.sums N)
  tapeApart : Disjoint (rg (a.vec+k) (n-k)) (rg a.src length)

/-- The data operand bounds for the prefix. Arbitrary initial scratch,
old destination words and unselected record values are allowed. -/
structure Bounds (W : Window) (x : Batch n k p last) : Prop where
  positive : 0 < Suffix.total x.tab
  totalBits : (Suffix.total x.tab).size ≤ W.width
  countBits : (p+2).size ≤ W.width
  small : ∀ j, bits (x.selected j) ≤ (W.env 0).width

/-- The entry condition does not constrain register 253 or any temporary.
The only array of weights consumed is the inclusive cumulative array. -/
structure Resident (x : Batch n k p last) (a : Bases) (m : Memory) : Prop
    extends Pointers m a.table a.vec n k, PickTicket.Table m a.sums (Suffix.lookup x.tab) where
  attempts : m 212 = ((p+2 : ℕ) : ℤ)
  start : m 213 = (a.src : ℤ)
  zero : m 214 = 0
  tags : Pilot.B.Tagged m a.src (List.ofFn x.tape)
  records : ∀ i, WordsAt m (rowBase a.table (n-k) i) (vw (x.xs.get i))

theorem Layout.pick (b : Layout W a n k x.xs.length (x.first+last)) (g : Bounds W x) :
    PickTicket.Bounds W a.sums x.xs.length a.src (p+2) (Suffix.total x.tab) :=
  PickTicket.Bounds.of_high b.sumsHigh b.srcHigh b.sumsEnd
    ((Nat.add_le_add_left (Nat.le_add_right x.first last) _).trans b.tapeEnd) g.totalBits g.countBits

theorem Resident.slice (h : Resident x a m) : Slice (a := x.first) (b := last) m a.src x.tape :=
  (slice_iff _).mpr h.tags

theorem Resident.entry (h : Resident x a m) :
    PickTicket.Entry m a.sums a.src (Suffix.lookup x.tab) x.fallback x.front :=
  ⟨h.toTable, h.attempts, h.start, h.zero, h.slice.front⟩

theorem outside {addr size j : ℕ} (high : 256 < addr)
    (sep : Disjoint (rg (a.vec+k) (n-k)) (rg addr size)) (lo : addr ≤ j) (hi : j < addr+size) :
    j ∉ writes a.vec n k := by
  have h : j ∉ rg (a.vec+k) (n-k) :=
    fun hj => Finset.disjoint_left.mp sep hj (mem_rg.mpr ⟨lo,hi⟩)
  rw [mem_rg] at h
  rw [mem_writes, PickTicket.mem_writes]
  omega

theorem Resident.frame (h : Resident x a m) (b : Layout W a n k x.xs.length (x.first+last))
    (f : SameOutside (writes a.vec n k) m u) : Resident x a u := by
  have vec := b.vecHigh
  have reg (l : ℕ) (ok : 210 ≤ l ∧ l ≤ 214 ∨ l = 217 ∨ 248 ≤ l ∧ l ≤ 255 ∧ l ≠ 253) :
      u l = m l := by
    apply f
    rw [mem_writes, PickTicket.mem_writes]
    omega
  refine ⟨⟨(reg 217 (by decide)).trans h.tablePtr, (reg 248 (by decide)).trans h.dim,
      (reg 250 (by decide)).trans h.vecPtr, (reg 251 (by decide)).trans h.cut⟩,
    ⟨(reg 210 (by decide)).trans h.ptr, (reg 211 (by decide)).trans h.len, fun i =>
      (f _ (outside b.sumsHigh b.sumsApart (by omega) (by omega))).trans (h.cells i)⟩,
    (reg 212 (by decide)).trans h.attempts, (reg 213 (by decide)).trans h.start,
    (reg 214 (by decide)).trans h.zero, ?_, ?_⟩
  · apply Draw.tagged_ofFn_iff.mpr
    intro i
    have hi : i.val < x.first+last := i.isLt
    exact (f _ (outside b.srcHigh b.tapeApart (by omega) (by omega))).trans
      (Draw.tagged_ofFn_iff.mp h.tags i)
  · intro i
    apply CenterRAM.coord_fields.mpr
    intro j
    obtain ⟨lo,hi⟩ := row_range a.table (n-k) i
    exact (f _ (outside b.tableHigh b.apart (by omega) (by omega))).trans
      (CenterRAM.coord_fields.mp (h.records i) j)

end CVPRelease.PickRow
