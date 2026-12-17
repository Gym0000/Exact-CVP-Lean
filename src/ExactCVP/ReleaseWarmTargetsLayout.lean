import ExactCVP.ReleaseWarmTargetsRow

/-! # Slices of the full arrays and the row boundary contract -/

namespace CVPRelease.WarmTargets

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, addressBits → addrBits
open LinftySVP.Algorithm.Structured.Op renaming instruction → instrOf, eval → evalOp,
  writeAddress → writtenAt

open Spec ActualTags

variable {W : Window} {s z : Mem} {m n b k p l : ℕ} {d : Bases}
  {B : Basis m n} {t : Fin m → ℚ} {w : Fin n → Bool}

def inputWords (d : Bases) (m n : ℕ) :=
  rg d.matrix (2*n*m) ∪ rg d.target (2*m) ∪ rg d.tape n

def outputWords (d : Bases) (m : ℕ) := rg d.left (2*m) ∪ rg d.right (2*m)

/-- The read-only areas may overlap if their contents agree. For sampling a
fresh tape, the tape area must also be disjoint from the rational fields. -/
structure Layout (W : Window) (d : Bases) (m n : ℕ) : Prop where
  tape : Area W d.tape n
  matrix : Area W d.matrix (2*n*m)
  target : Area W d.target (2*m)
  left : Area W d.left (2*m)
  right : Area W d.right (2*m)
  split : apart d.left (2*m) d.right (2*m)
  sep : Disjoint (inputWords d m n) (outputWords d m)

structure Inputs (s : Mem) (d : Bases) (B : Basis m n) (t : Fin m → ℚ)
    (w : Fin n → Bool) : Prop where
  matrix : MatrixAt s d.matrix B
  target : ArrayAt s d.target t
  tape : TapeRAM.Resident s d.tape w

structure Widths (b : ℕ) (B : Basis m n) (t : Fin m → ℚ) : Prop where
  matrix : ∀ i j, Fits b (B i j)
  target : ∀ i, Fits b (t i)

theorem Area.slot (h : Area W p (l*m)) (i : Fin m) : Area W (p+l*i.val) l := by
  have := Nat.mul_le_mul_left l i.isLt
  rw [Nat.mul_succ] at this
  exact ⟨h.low.trans_le (Nat.le_add_right ..), by have := h.high; omega⟩

theorem Layout.rowSpace (h : Layout W d m n) (i : Fin m) : RowSpace W (d.advance n i.val) n := by
  refine ⟨h.tape, h.matrix.slot i, h.target.slot i, h.left.slot i, h.right.slot i, ?_⟩
  change apart (d.left+2*i.val) 2 (d.right+2*i.val) 2
  have := h.split
  unfold apart at *
  omega

theorem Layout.count (h : Layout W d m n) : m ≤ W.hi := by
  have := h.left.high
  omega

theorem Layout.room (h : Layout W d m n) : ctl < W.hi := by
  have := h.tape.low
  have := h.tape.high
  change 256 < W.hi
  omega

theorem row_subset (d : Bases) (i : Fin m) :
    writes (d.left+2*i.val) (d.right+2*i.val) 1 ⊆ writes d.left d.right m := by
  intro j hj
  rw [mem_writes, mem_scratch, mem_computing, mem_folding] at hj ⊢
  omega

theorem Layout.preserve (h : Layout W d m n) (fr : SameOutside (writes d.left d.right m) s z)
    (i : ℕ) (hi : i ∈ inputWords d m n) : z i = s i := by
  have off := Finset.disjoint_left.mp h.sep hi
  simp only [outputWords, Finset.mem_union, mem_rg] at off
  have low : 257 < i := by
    have := h.tape.low
    have := h.matrix.low
    have := h.target.low
    simp only [inputWords, Finset.mem_union, mem_rg] at hi
    omega
  apply fr
  rw [mem_writes, mem_scratch, mem_computing, mem_folding]
  omega

theorem MatrixAt.keep (h : MatrixAt s p B)
    (same : ∀ i, p ≤ i → i < p+2*n*m → z i = s i) : MatrixAt z p B := by
  intro i
  have bound := Nat.mul_le_mul_left (2*n) i.isLt
  rw [Nat.mul_succ] at bound
  exact (h i).keep fun _ lo hi => same _ (by omega) (by omega)

theorem Inputs.keep (src : Inputs s d B t w) (h : Layout W d m n)
    (fr : SameOutside (writes d.left d.right m) s z) : Inputs z d B t w := by
  refine ⟨src.matrix.keep ?_, src.target.keep ?_, fun i => (h.preserve fr _ ?_).trans (src.tape i)⟩
  · intro i lo hi
    exact h.preserve fr _ (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_rg.mpr ⟨lo, hi⟩)))
  · intro i lo hi
    exact h.preserve fr _ (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_rg.mpr ⟨lo, hi⟩)))
  · exact Finset.mem_union_right _ (mem_rg.mpr ⟨by omega, by omega⟩)

/-- The two stored pairs refer to the exact full-order queries of the release. -/
structure Stored (s : Mem) (d : Bases) (b : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (w : Fin n → Bool) (i : Fin m) : Prop where
  left : PairAt s (d.left + 2*i.val) ((queries B t w).1 i)
  right : PairAt s (d.right + 2*i.val) ((queries B t w).2 i)
  leftBits : Fits (width n b) ((queries B t w).1 i)
  rightBits : Fits (halfBits n b) ((queries B t w).2 i)

/-- A single invocation in a larger matrix. The write prefix is restricted
to scratch and this row's two pairs, including during both gcd loops. -/
theorem row_runs (h : Layout W d m n) (wide : width n b ≤ W.width) (fields : Widths b B t)
    (src : Inputs s d B t w) (i : Fin m) (hk : k+1 ≤ m)
    (regs : Regs s (d.advance n i.val) n (k+1)) :
    Runs W row s (rowTicks n b) (writes (d.left+2*i.val) (d.right+2*i.val) 1)
      (fun z => Regs z (d.advance n (i.val+1)) n k ∧ Stored z d b B t w i) := by
  apply (single_row (h.rowSpace i) (hk.trans h.count) wide (fields.matrix i) (fields.target i)
    regs (src.matrix i) (src.target i) src.tape).result
  rintro z _ ⟨next, left, right, wl, wr⟩
  rw [advance_next] at next
  refine ⟨next, ?_⟩
  obtain ⟨eq1, eq2⟩ := queries_row B t w i
  constructor
  · rw [eq1]; exact left
  · rw [eq2]; exact right
  · rw [eq1]; exact wl
  · rw [eq2]; exact wr

theorem Stored.later {i j : Fin m} (out : Stored s d b B t w i)
    (h : Layout W d m n) (before : i.val < j.val)
    (fr : SameOutside (writes (d.left+2*j.val) (d.right+2*j.val) 1) s z) :
    Stored z d b B t w i := by
  have := h.left.low
  have := h.right.low
  have sep := h.split
  unfold apart at sep
  refine ⟨out.left.keep ?_, out.right.keep ?_, out.leftBits, out.rightBits⟩
  all_goals
    intro a lo hi
    apply fr
    rw [mem_writes, mem_scratch, mem_computing, mem_folding]
    omega

#print axioms row_runs
#print axioms Stored.later

end CVPRelease.WarmTargets
