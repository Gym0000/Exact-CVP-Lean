import ExactCVP.ReleaseOtherRowsPass

/-! # Read-only data, the reused vector and the output frame -/

namespace CVPRelease.OtherRows

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (Buffer keepRow keepTable row_sub)

/-- Absolute word addresses. Each row has exactly its mathematical length. -/
structure Bases where
  matrix : ℕ
  shift : ℕ
  rows : ℕ
  second : ℕ
  work : ℕ
  out : ℕ

def payload (b : Bases) (v m n : ℕ) := rg b.work n ∪ rg b.out (v*m)

def rowTemps : Finset ℕ := (MatVec.scratch ∪ Pass.temps) ∪ {214,234}
def scratch : Finset ℕ := rowTemps ∪ {213,216,231,232,233}

def writes (b : Bases) (v m n : ℕ) := scratch ∪ payload b v m n

def rowWrites {v : ℕ} (b : Bases) (m n : ℕ) (i : Fin v) :=
  rowTemps ∪ (rg b.work n ∪ rg (b.out+i.val*m) m)

/-- Exclusive ends. Read-only inputs are allowed to overlap. The length
bound on v also covers the case of two zero strides. -/
structure Layout (W : Window) (b : Bases) (v m n : ℕ) : Prop where
  count : v ≤ W.hi
  matrix : Buffer W b.matrix (m*n)
  shift : Buffer W b.shift n
  rows : Buffer W b.rows (v*n)
  second : Buffer W b.second m
  work : Buffer W b.work n
  out : Buffer W b.out (v*m)
  separate : Disjoint (rg b.work n) (rg b.out (v*m))
  matrixFree : Disjoint (rg b.matrix (m*n)) (payload b v m n)
  shiftFree : Disjoint (rg b.shift n) (payload b v m n)
  rowsFree : Disjoint (rg b.rows (v*n)) (payload b v m n)
  secondFree : Disjoint (rg b.second m) (payload b v m n)

/-- The descriptors shared with LabelMaterial have the same meaning.
Its product pass preserves all five additional arguments in 215 and 217–220. -/
structure Args (b : Bases) (v m n : ℕ) (s : Memory) : Prop where
  num : s 210 = (m : ℤ)
  cols : s 211 = (n : ℤ)
  matrix : s 212 = (b.matrix : ℤ)
  work : s 215 = (b.work : ℤ)
  rows : s 217 = (b.rows : ℤ)
  second : s 218 = (b.second : ℤ)
  out : s 219 = (b.out : ℤ)
  count : s 220 = (v : ℤ)
  shift : s 223 = (b.shift : ℤ)

variable {W : Window} {b : Bases} {s z : Memory} {v m n w : ℕ}
  {C : Twice.Cleared m n} {Y : IntTable v n} {h : Fin n → ℤ}

structure Entry (b : Bases) (C : Twice.Cleared m n) (Y : IntTable v n)
    (h : Fin n → ℤ) (s : Memory) : Prop where
  args : Args b v m n s
  matrix : TableAt s b.matrix C.matrix
  shift : RowAt s b.shift h
  rows : TableAt s b.rows Y
  second : RowAt s b.second C.second

structure Bounds (w : ℕ) (C : Twice.Cleared m n) (Y : IntTable v n) (h : Fin n → ℤ) : Prop where
  matrix : FitsTable w C.matrix
  shift : Fits w h
  rows : FitsTable w Y
  second : Fits w C.second

def lifted (h y : Fin n → ℤ) : Fin n → ℤ := fun j => 2*y j+h j

def values (C : Twice.Cleared m n) (Y : IntTable v n) (h : Fin n → ℤ) : IntTable v m :=
  fun i => C.V' h (Y i)

structure Result (b : Bases) (C : Twice.Cleared m n) (Y : IntTable v n)
    (h : Fin n → ℤ) (s : Memory) : Prop where
  input : Entry b C Y h s
  out : TableAt s b.out (values C Y h)

theorem mem_rowTemps {j : ℕ} : j ∈ rowTemps ↔
    (20 ≤ j ∧ j < 30) ∨ j = 200 ∨ j = 202 ∨ j = 214 ∨ (234 ≤ j ∧ j ≤ 238) ∨ j = 256 := by
  simp only [rowTemps, Finset.mem_union, MatVec.mem_scratch, Pass.temps, Finset.mem_insert,
    Finset.mem_singleton]
  omega

theorem mem_scratch {j : ℕ} : j ∈ scratch ↔
    (20 ≤ j ∧ j < 30) ∨ j = 200 ∨ j = 202 ∨ j = 213 ∨ j = 214 ∨ j = 216 ∨
    (231 ≤ j ∧ j ≤ 238) ∨ j = 256 := by
  simp only [scratch, Finset.mem_union, mem_rowTemps, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem protect {p d : ℕ} (buf : Buffer W p d) (free : Disjoint (rg p d) (payload b v m n)) :
    Disjoint (rg p d) (writes b v m n) := by
  refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_left.mpr ?_, free⟩
  intro a ha e
  have := buf.above ha
  rw [mem_scratch] at e
  omega

theorem Layout.high (l : Layout W b v m n) {j : ℕ} (e : j ∈ payload b v m n) : 256 < j :=
  (Finset.mem_union.mp e).elim l.work.above l.out.above

theorem Layout.fixed (l : Layout W b v m n) {j : ℕ} (lo : j ≤ 256) (free : j ∉ scratch) :
    j ∉ writes b v m n :=
  fun e => (Finset.mem_union.mp e).elim free (fun f => Nat.not_lt_of_ge lo (l.high f))

theorem Entry.keep (d : Entry b C Y h s) (l : Layout W b v m n)
    (fr : SameOutside (writes b v m n) s z) : Entry b C Y h z := by
  refine ⟨?_, keepTable d.matrix (protect l.matrix l.matrixFree) fr,
    keepRow d.shift (protect l.shift l.shiftFree) fr, keepTable d.rows (protect l.rows l.rowsFree) fr,
    keepRow d.second (protect l.second l.secondFree) fr⟩
  constructor <;> refine (fr _ (l.fixed (by decide) (by decide))).trans ?_
  · exact d.args.num
  · exact d.args.cols
  · exact d.args.matrix
  · exact d.args.work
  · exact d.args.rows
  · exact d.args.second
  · exact d.args.out
  · exact d.args.count
  · exact d.args.shift

theorem row_sub_writes (b : Bases) (m n : ℕ) (i : Fin v) :
    rowWrites b m n i ⊆ writes b v m n :=
  Finset.union_subset_union Finset.subset_union_left
    (Finset.union_subset_union (Finset.Subset.refl _) (row_sub _ _ i))

theorem Layout.row_fixed (l : Layout W b v m n) (i : Fin v) {j : ℕ} (lo : j ≤ 256)
    (free : j ∉ rowTemps) : j ∉ rowWrites b m n i := by
  intro e
  rcases Finset.mem_union.mp e with e | e
  · exact free e
  · exact Nat.not_lt_of_ge lo (l.high (Finset.union_subset_union
      (Finset.Subset.refl _) (row_sub _ _ i) e))

theorem writes_card (l : Layout W b v m n) : (writes b v m n).card = 24+n+v*m := by
  have sep : Disjoint scratch (payload b v m n) := by
    apply Finset.disjoint_left.mpr
    intro i hi e
    have := l.high e
    rw [mem_scratch] at hi
    omega
  rw [writes, Finset.card_union_of_disjoint sep, show scratch.card = 24 by decide, payload,
    Finset.card_union_of_disjoint l.separate]
  simp [rg, Nat.add_assoc]

#print axioms values
#print axioms Entry.keep
#print axioms writes_card

end CVPRelease.OtherRows
