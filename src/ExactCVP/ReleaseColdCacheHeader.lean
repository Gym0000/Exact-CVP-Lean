import ExactCVP.ReleaseColdCacheOrigin

/-! # The simultaneous readback interface for later trials -/
namespace CVPRelease.ColdCache

open LinftySVP.Algorithm (Memory State Program WellFormed bits run)
open CVP.Parameters (Schedule Cost HasRate Fits hot cold)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open FlagLayout (Bases)
open CanonGate (start)
open CountGate (output)
open GridSwitch (listAt upperBase next)
open RSA.RAM.Lib (WordsAt)
open Edge (TableAt RowAt)

variable {m n g f b : ℕ} {c : Schedule} {A : Basis m n} {t : Fin m → ℚ}
  {x : Tapes n} {us : List (Coeff n)} {a : Bases} {s v : Memory}
  {z y : State} {P : Program}

/-- Fields, row scores, moves and the original change of basis are still
available independently of the two packed column layouts. -/
structure Header (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (a : Bases) (g : ℕ) (s : Memory) : Prop where
  flags : FlagBank.Current c (cvpBits A t).length (Twice.inputDen A t) a n
    (GramRebase.current A t x n) (GramScale.rhs A t) (replay A x n).change s
  startHigh : 265 ≤ start A x a
  fields : s 239 = (start A x a : ℤ)
  wire : WordsAt s (start A x a) (CVPRelease.Input.fields (replay A x n).basis t)
  pointers : CanonRows.Pointers (start A x a) m n s
  scale : s 220 = (Twice.inputDen (replay A x n).basis t : ℤ)
  matrix : TableAt s (matrixBase A x a) (ScoreRAM.clearedX (replay A x n).basis t)
  target : RowAt s (targetBase A x a) (ScoreRAM.clearedV (replay A x n).basis t)
  zeros : RowAt s (CanonRows.zeros (start A x a) m n) (0 : Coeff m)
  moveCount : s 105 = (us.length : ℤ)
  moveHeight : s 231 = (MoveLimits.height A x : ℤ)
  moves : TableAt s (output A x a) us.get
  room : output A x a + us.length*n ≤ g
  old : a.free ≤ output A x a
  grid : WordsAt s (BasisGrid.gridBase a m n) (GridRAM.pack (FilterWidths.grid A x))

theorem Origin.header (h : Origin c A t x us a g s) : Header c A t x us a g s := by
  obtain ⟨r, d, prev, regs⟩ := h.previous
  have lay := d.layout
  obtain ⟨lo, mid, hi⟩ := grid_high lay x
  have old := d.old
  have room := d.room
  have endp : CanonRows.zeros (start A x a) m n + m ≤ g :=
    (Nat.le_add_right ..).trans d.room
  have before : FlagBank.Before a.free r.mem s := fun j l k => prev j l (by omega)
  have flags : FlagBank.Current c (cvpBits A t).length (Twice.inputDen A t) a n
      (GramRebase.current A t x n) (GramScale.rhs A t) (replay A x n).change s :=
    FlagBank.Current.keep ⟨lay, d.head, d.packed, d.change⟩
      (fun i l k => regs i (by unfold tracked; omega)) before
  have pointers : CanonRows.Pointers (start A x a) m n s :=
    ⟨(regs _ (by unfold tracked; decide)).trans d.scorePtrs.matrix,
      (regs _ (by unfold tracked; decide)).trans d.scorePtrs.rhs,
      (regs _ (by unfold tracked; decide)).trans d.scorePtrs.zero,
      (regs _ (by unfold tracked; decide)).trans d.scorePtrs.next⟩
  have score : start A x a + CVPRelease.Input.fieldCount m n = matrixBase A x a := rfl
  have tgt : matrixBase A x a + m*n = targetBase A x a := rfl
  have zero : targetBase A x a + m = CanonRows.zeros (start A x a) m n := rfl
  refine ⟨flags, by omega, (regs _ (by unfold tracked; decide)).trans d.fields, ?_, pointers,
    (regs _ (by unfold tracked; decide)).trans d.scale, ?_, ?_, ?_,
    (regs _ (by unfold tracked; decide)).trans d.moveCount,
    (regs _ (by unfold tracked; decide)).trans d.moveHeight,
    FlagBank.table d.moves (by omega) room prev, room, old, ?_⟩
  · intro i
    have idx := i.isLt.trans_eq (CVPRelease.Input.fields_length _ _)
    exact (prev _ (by omega) (by omega)).trans (d.currentWire i)
  · have data := d.matrix
    rw [d.scorePtrs.matrix, Int.toNat_natCast] at data
    rw [score_columns]
    exact FlagBank.table data (by omega) (by omega) prev
  · have data := d.target
    rw [d.scorePtrs.rhs, Int.toNat_natCast] at data
    rw [score_rhs]
    intro i
    exact (prev _ (by omega) (by omega)).trans (data i)
  · have data := d.zeros
    rw [d.scorePtrs.zero, Int.toNat_natCast] at data
    exact fun i => (prev _ (by omega) (by omega)).trans (data i)
  · intro i
    have gridLow := BasisGrid.grid_high lay
    have gridEnd := Positions.grid_end d
    have len := i.isLt.trans_eq (GridRAM.pack_length _)
    exact (prev _ (by omega) (by omega)).trans (d.grid i)

theorem Header.input (h : Header c A t x us a g s) (le : g ≤ f)
    (ptr : s 212 = (f : ℤ)) (clean : Guest.Clean f s) :
    Input (matrixBase A x a) (targetBase A x a) f (replay A x n).basis t s := by
  have low : 265 ≤ matrixBase A x a := h.startHigh.trans (Nat.le_add_right ..)
  have tgt : matrixBase A x a + m*n = targetBase A x a := rfl
  have stop : targetBase A x a + m + m = output A x a := rfl
  have room := h.room
  exact ⟨h.flags.bank.rank, h.flags.bank.rows, h.scale, h.pointers.matrix, h.pointers.rhs, ptr,
    low, by omega, by omega, by omega, h.matrix, h.target, clean⟩

theorem Origin.samples (h : Origin c A t x us a g s) :
    GridArgs.Samples (replay A x n).basis c us s ∧
    GridArgs.Counters c n (GridArgs.height (replay A x n).basis) s := by
  have reg := h.header
  have k := h.total
  have input : GridArgs.Input c n (GridArgs.height (replay A x n).basis) (output A x a) s :=
    ⟨reg.flags.bank.rank, reg.flags.bank.divisor, reg.moveHeight,
      reg.moveCount.trans (congrArg (fun j : ℕ => (j : ℤ)) k), reg.pointers.next⟩
  have args : GridArgs.Result c n (GridArgs.height (replay A x n).basis) (output A x a) s :=
    ⟨input, h.lists.counters⟩
  have data : MoveStream.read s n (output A x a) (GridArgs.hotCount (replay A x n).basis c) = us := by
    rw [← k]
    apply List.ext_getElem (MoveStream.read_length ..)
    intro i _ hi
    rw [MoveStream.read_get _ _ _ _ _ hi]
    exact funext (reg.moves ⟨i, hi⟩)
  exact ⟨args.samples data, h.lists.counters⟩

theorem Origin.turns (h : Origin c A t x us a g s) (search : Warm.Search n PMF) :
    Positions.actual (replay A x n).basis t s search =
      GridOrder.turns (replay A x n).basis t c us search := by
  obtain ⟨sampled, ctr⟩ := h.samples
  have eq := sampled.turns_eq t search ctr
  rw [GridArgs.turns, GridArgs.coldScales, GridArgs.hotScales, ctr.lower, ctr.upper,
    Int.toNat_natCast, Int.toNat_natCast] at eq
  rw [Positions.actual, h.lists.read.1, h.lists.read.2]
  exact eq

theorem Origin.law (h : Origin c A t x us a g s) (Z : Program) (T : ℕ → ℕ) :
    Positions.walk (replay A x n).basis t s c Z T =
      StreamGate.walk (replay A x n).basis t c Z T us := by
  rw [Positions.walk, h.turns]; rfl

/-- Recover the complete entry convention from Positions without
assuming that the old-scale columns use the canonical multiplier. -/
theorem entry (r : Positions.Ready c A t x us z) :
    ∃ a g, Origin c A t x us a g z.mem ∧
      Input (matrixBase A x a) (targetBase A x a) (frontier c A x g) (replay A x n).basis t z.mem ∧
      (frontier c A x g).size ≤ FilterPrice.pointers c n (cvpBits A t).length := by
  obtain ⟨a, g, src, ptr⟩ := origin r
  have clean := r.clean
  have bound := r.bound
  rw [ptr, Int.toNat_natCast] at clean bound
  obtain ⟨lo, hi, top⟩ := order c A x g
  exact ⟨a, g, src, src.header.input (by omega) ptr clean, bound⟩

#print axioms Origin.header
#print axioms Header.input
#print axioms Origin.samples
#print axioms Origin.turns
#print axioms Origin.law
#print axioms entry
end CVPRelease.ColdCache
