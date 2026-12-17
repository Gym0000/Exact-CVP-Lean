import ExactCVP.ReleaseOrientForkCode

/-! # Read-only buffers, output convention and allocation from the tested cutoff -/

namespace CVPRelease.OrientFork

open LinftySVP.Algorithm (Memory Program State run bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment SameOutside Op testState testState_pc transfer
  transfer_pc transfer_mem)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open Spec (Basis Coeff)
open Edge (Fits RowAt TableAt ExactRun rowView)

variable {m n : ℕ}

variable {r : Request m n} {s y z : Memory} {W : Window} {k : ℕ}

structure Below (F p d : ℕ) : Prop where
  high : 258 ≤ p
  last : p+d ≤ F

/-- No disjointness among read-only arguments is required. Empty regions
may start at F. No assumption on the old writable memory occurs here. -/
structure Layout (r : Request m n) : Prop where
  left : Below r.F r.x (r.u*n)
  right : Below r.F r.y (r.v*n)
  shift : Below r.F r.shift n
  matrix : Below r.F r.matrix (m*n)
  target : Below r.F r.target m

theorem Layout.high (l : Layout r) : 258 ≤ r.F :=
  l.shift.high.trans ((Nat.le_add_right ..).trans l.shift.last)

structure Registers (r : Request m n) (s : Memory) : Prop where
  rows : s 120 = (m : ℤ)
  cols : s 121 = (n : ℤ)
  q : s 122 = (r.c.q : ℤ)
  h : s 123 = (r.c.h : ℤ)
  u : s 124 = (r.u : ℤ)
  v : s 125 = (r.v : ℤ)
  x : s 126 = (r.x : ℤ)
  y : s 127 = (r.y : ℤ)
  shift : s 128 = (r.shift : ℤ)
  free : s 129 = (r.F : ℤ)
  matrix : s 130 = (r.matrix : ℤ)
  target : s 131 = (r.target : ℤ)

/-- Exactly the runtime data at the fork. Widths are separate proof
parameters. Only q must be positive. -/
structure Raw (r : Request m n) (s : Memory) : Prop where
  pos : 0 < r.c.q
  layout : Layout r
  regs : Registers r s
  left : TableAt s r.x r.xs.get
  right : TableAt s r.y r.ys.get
  shift : RowAt s r.shift (ActualTags.bitLift r.w)
  matrix : TableAt s r.matrix (ScoreRAM.clearedX r.B r.t)
  target : RowAt s r.target (ScoreRAM.clearedV r.B r.t)

structure Width (r : Request m n) (k : ℕ) : Prop where
  left : ∀ x ∈ r.xs, Fits k x
  right : ∀ y ∈ r.ys, Fits k y

/-- The ambient bank includes the complete interval 120 through 199.
Word 257 and any unused gaps in the high input area survive as well. -/
structure Keep (F : ℕ) (s y : Memory) : Prop where
  bank : ∀ j, 120 ≤ j → j < 200 → y j = s j
  high : ∀ j, 256 < j → j < F → y j = s j

variable {F H p d : ℕ}

theorem Keep.trans (h : Keep F s y) (g : Keep F y z) : Keep F s z :=
  ⟨fun i a b => (g.bank i a b).trans (h.bank i a b),
   fun i a b => (g.high i a b).trans (h.high i a b)⟩

theorem Keep.row (h : Keep F s y) (l : Below F p d) {x : Coeff d} (old : RowAt s p x) :
    RowAt y p x := by
  have := l.high
  have := l.last
  exact fun i => (h.high _ (by omega) (by omega)).trans (old i)

theorem Keep.table (h : Keep F s y) (l : Below F p (d*n))
    {X : Split.IntTable d n} (old : TableAt s p X) : TableAt y p X :=
  Edge.tableAt_iff_flat.mpr (h.row l (Edge.tableAt_iff_flat.mp old))

theorem Raw.keep (a : Raw r s) (h : Keep r.F s y) : Raw r y := by
  have b := h.bank
  exact ⟨a.pos, a.layout,
    ⟨(b 120 (by decide) (by decide)).trans a.regs.rows,
     (b 121 (by decide) (by decide)).trans a.regs.cols,
     (b 122 (by decide) (by decide)).trans a.regs.q,
     (b 123 (by decide) (by decide)).trans a.regs.h,
     (b 124 (by decide) (by decide)).trans a.regs.u,
     (b 125 (by decide) (by decide)).trans a.regs.v,
     (b 126 (by decide) (by decide)).trans a.regs.x,
     (b 127 (by decide) (by decide)).trans a.regs.y,
     (b 128 (by decide) (by decide)).trans a.regs.shift,
     (b 129 (by decide) (by decide)).trans a.regs.free,
     (b 130 (by decide) (by decide)).trans a.regs.matrix,
     (b 131 (by decide) (by decide)).trans a.regs.target⟩,
    h.table a.layout.left a.left, h.table a.layout.right a.right, h.row a.layout.shift a.shift,
    h.table a.layout.matrix a.matrix, h.row a.layout.target a.target⟩

/-- All fixed code uses only these low cells and the explicit sparse buffer. -/
def low : Finset ℕ := rg 20 34 ∪ rg 200 26 ∪ {256}

theorem mem_low {i : ℕ} : i ∈ low ↔
    ((20 ≤ i ∧ i < 54) ∨ (200 ≤ i ∧ i < 226)) ∨ i = 256 := by
  simp only [low, Finset.mem_union, mem_rg, Finset.mem_singleton]

theorem keep_low (h : SameOutside low s y) (F : ℕ) : Keep F s y :=
  ⟨fun _ _ _ => h _ (by rw [mem_low]; omega), fun _ _ _ => h _ (by rw [mem_low]; omega)⟩

theorem clean_low (h : SameOutside low s y) (hi : 258 ≤ F) (clean : Guest.Clean F s) :
    Guest.Clean F y :=
  fun _ ge => (h _ (by rw [mem_low]; omega)).trans (clean _ ge)

def writes (r : Request m n) := low ∪ SparsePairs.outputs r.bases r.count n

theorem mem_writes {i : ℕ} : i ∈ writes r ↔ i ∈ low ∨ (r.F ≤ i ∧ i < r.stop) := by
  simp only [writes, Finset.mem_union, SparsePairs.outputs, Request.bases, mem_rg, Request.stop]
  apply or_congr_right
  omega

theorem keep_writes (l : Layout r) (h : SameOutside (writes r) s y) : Keep r.F s y := by
  have := l.high
  constructor <;> intro j a b <;> apply h <;> rw [mem_writes, mem_low] <;> omega

theorem after_stop (l : Layout r) (h : SameOutside (writes r) s y) :
    ∀ i ≥ r.stop, y i = s i := by
  have := l.high
  intro i ge
  unfold Request.stop at ge
  exact h _ (by rw [mem_writes, mem_low]; unfold Request.stop; omega)

theorem search_sub (r : Request m n) :
    SparsePairs.searchWrites r.bases r.count n ⊆ writes r := by
  intro j hj
  rw [SparsePairs.mem_searchWrites] at hj
  rw [writes, Finset.mem_union, mem_low]
  exact hj.imp_left (fun _ => by omega)

theorem Layout.search (l : Layout r) (space : r.stop ≤ W.hi) :
    SparsePairs.Layout W r.bases m n r.u r.v := by
  have := l.high
  unfold Request.stop Request.count at space
  have read (p d : ℕ) (b : Below r.F p d) : SparsePairs.Readable W r.bases (r.u*r.v) n p d := by
    have := b.last
    refine ⟨⟨b.high, by omega⟩, Finset.disjoint_left.mpr ?_⟩
    intro j hj out
    simp only [Request.bases, Request.count, SparsePairs.outputs, Finset.mem_union, mem_rg] at hj out
    omega
  exact ⟨read _ _ l.left, read _ _ l.right, read _ _ l.shift, read _ _ l.matrix,
    read _ _ l.target, ⟨l.high, by change r.F + r.u*r.v*n ≤ _; omega⟩,
    ⟨by simp only [Request.bases]; omega, by simp only [Request.bases, Request.count]; omega⟩,
    ⟨by simp only [Request.bases]; omega, space⟩,
    apart_disjoint (.inl le_rfl), apart_disjoint (.inl (Nat.le_add_right ..)),
    apart_disjoint (.inl le_rfl)⟩

/-- The result is a genuine nonnegative pointer, even for a zero rank
or a double miss. Neither the flag nor another length test is needed. -/
structure Resident (F : ℕ) (x : Coeff n) (y : Memory) : Prop where
  pointer : ∃ p T : ℕ, y 217 = (p : ℤ) ∧ y 225 = (T : ℤ) ∧
    258 ≤ p ∧ F ≤ T ∧ p+n ≤ T ∧ RowAt y p x ∧ Guest.Clean T y

def read (n : ℕ) (s : Memory) := rowView s (s 217).toNat n

theorem Resident.read_eq {x : Coeff n} (a : Resident F x y) : read n y = x := by
  obtain ⟨p, _, ptr, _, _, _, _, row, _⟩ := a.pointer
  rw [read, ptr, Int.toNat_natCast]
  exact funext row

theorem Resident.keep {x : Coeff n} (a : Resident F x s) (h : SameOutside {256} s y) :
    Resident F x y := by
  obtain ⟨p, T, ptr, tail, hi, ge, last, row, clean⟩ := a.pointer
  exact ⟨p, T, (h _ (by decide)).trans ptr, (h _ (by decide)).trans tail, hi, ge, last,
    fun i => (h _ (by simp; omega)).trans (row i),
    fun _ bound => (h _ (by simp; omega)).trans (clean _ bound)⟩

#print axioms Raw.keep
#print axioms Layout.search
#print axioms keep_writes
#print axioms Resident.read_eq

end CVPRelease.OrientFork

