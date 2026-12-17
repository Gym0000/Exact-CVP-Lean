import ExactCVP.ReleaseStreamComplete

/-!
# Live input data of the remaining grid program

The stream loop used one word preceding the integer row copy for its
counter. This word belongs to obsolete scratch. It is outside both the
column and target payload and the original transformation.
-/
namespace CVPRelease.GridInput
open LinftySVP.Algorithm (Memory State Program WellFormed)
open CVP.Parameters (Schedule)
open Spec (Basis Coeff cvpBits)
open FlagLayout (Bases)
open Greedy (replay Tapes)
open GramRebase (current stageWidth)
open BasisGrid (rowBase gridBase fieldBase)
open CountGate (output)
open CanonGate (start)
open MoveLimits (count height)
open RSA.RAM.Lib (WordsAt)
open Edge (TableAt RowAt)

variable {c : Schedule} {m n : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {z : State} {a : Bases} {us : List (Coeff n)}

/-- The data are interpreted only through their actual addresses.
The canonical and the original common multipliers are separate. -/
structure Input (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (a : Bases) (f : ℕ) (z : State) : Prop where
  live : z.halted = false
  well : WellFormed z
  layout : FlagLayout.Layout (cvpBits A t).length m n a
  head : FlagLayout.Header c (cvpBits A t).length m n (Twice.inputDen A t) a n z.mem
  packed : GramRAM.Packed z.mem a.cols (current A t x n) (GramScale.rhs A t)
  change : TableAt z.mem a.change (replay A x n).change
  p : z.mem 212 = (f:ℤ)
  clean : Guest.Clean f z.mem
  cap : f.size ≤ StreamCharge.cap c n (cvpBits A t).length
  old : a.free ≤ output A x a
  room : output A x a + us.length*n ≤ f
  movePtr : z.mem 224 = (output A x a:ℤ)
  moveCount : z.mem 105 = (us.length:ℤ)
  moveHeight : z.mem 231 = (height A x:ℤ)
  moves : TableAt z.mem (output A x a) us.get
  gridPtr : z.mem 110 = (gridBase a m n:ℤ)
  gridLength : z.mem 111 = (GridRAM.count m n (Grid.entryBits (replay A x n).basis):ℤ)
  grid : WordsAt z.mem (gridBase a m n)
    (GridRAM.pack (Grid.squares (Grid.matrixGrid (replay A x n).basis)))
  fields : z.mem 239 = (start A x a:ℤ)
  currentWire : WordsAt z.mem (start A x a) (CVPRelease.Input.fields (replay A x n).basis t)
  scorePtrs : CanonRows.Pointers (start A x a) m n z.mem
  scale : z.mem 220 = (Twice.inputDen (replay A x n).basis t:ℤ)
  matrix : TableAt z.mem (z.mem 221).toNat (Twice.prepare (replay A x n).basis t t 0).matrix
  target : RowAt z.mem (z.mem 222).toNat (Twice.prepare (replay A x n).basis t t 0).first
  zeros : RowAt z.mem (z.mem 223).toNat (0 : Coeff m)

theorem physical (full : LinearIndependent ℚ A.col) (hn : 0 < n)
    (ready : StreamGate.Ready c A t x us z) : ∃ a f, Input c A t x us a f z := by
  obtain ⟨a,r,launch,res⟩ := ready
  obtain ⟨s,v,h,fr⟩ := launch.previous
  obtain ⟨b,y,core,data⟩ := h.before.built
  let B := (replay A x n).basis
  let o := output A x a
  let d := start A x a
  have regs (i : ℕ) (track : MoveBank.tracked i) (i' : i ≠ 105) : z.mem i = v.mem i :=
    (res.regs _ track).trans (MoveLaunch.untouched fr (.inr ⟨track,i'⟩))
  have original (i : ℕ) (hi : 220 ≤ i ∧ i ≤ 224 ∨ 239 ≤ i ∧ i ≤ 255) : z.mem i = s.mem i :=
    (regs i (by unfold MoveBank.tracked;omega) (by omega)).trans
      (MoveControl.preserve h.keep i (by omega))
  have saved (i : ℕ) (lo : 258 ≤ i) (hi : i < o) (avoid : i ≠ rowBase a m n-1) :
      z.mem i = s.mem i :=
    (res.old _ lo hi avoid).trans ((MoveLaunch.untouched fr (.inl (by omega))).trans
      (MoveControl.preserve h.keep i (by omega)))
  obtain ⟨_,rows,_,_,_,inc⟩ := MoveLimits.locations h.before
  have loc := BasisGrid.rowBase_eq a m n
  have below : FlagBank.Before a.free s.mem z.mem := fun i lo hi =>
    saved i lo (by unfold o;omega) (by omega)
  have lay := h.before.layout
  have high := lay.colsHigh
  have dEqual : d ≤ o := inc
  have highRow := BasisGrid.row_high lay
  have afterRow : rowBase a m n ≤ d := (Nat.le_add_right ..).trans rows
  have offsets := BasisGrid.gridBase_eq a m n
  have beforeGrid : rowBase a m n ≤ gridBase a m n := by
    have := BasisGrid.rows_end a m n
    have := BasisGrid.unit_start a m n
    have := BasisGrid.unit_end a m n
    omega
  have safe (i : ℕ) (lo : rowBase a m n ≤ i) (hi : i < o) : z.mem i = s.mem i :=
    saved i (by omega) hi (by omega)
  have score := CanonRows.score_eq d m n
  have stop : o = d + CanonRows.extra m n := CanonRows.next_eq d m n
  unfold CanonRows.extra at stop
  have top : CanonRows.zeros d m n + m = o := rfl
  have zeroAt := CanonRows.zeros_eq d m n
  obtain ⟨f,ptr,lo,limit,clean⟩ := res.high
  have endAt : o + us.length*n ≤ f := by rw [res.length];exact (Nat.le_add_right ..).trans lo
  have pointers : CanonRows.Pointers d m n z.mem :=
    ⟨(original _ (by decide)).trans data.pointers.matrix,(original _ (by decide)).trans data.pointers.rhs,
     (original _ (by decide)).trans data.pointers.zero,(original _ (by decide)).trans data.pointers.next⟩
  refine ⟨a,f,res.live,res.well,lay,FlagBank.header core.header (fun i l u => original i (by omega)),
    FlagBank.packed core.packed high (lay.matrix.trans ((Nat.le_add_right ..).trans lay.transformation)) below,
    FlagBank.table h.before.original.change lay.changeHigh lay.transformation below,
    ptr,clean,(Nat.size_le_size (limit.trans (le_max_left ..))).trans (StreamCharge.size full launch).2,
    by omega,endAt,pointers.next,?_,?_,res.table,?_,?_,?_,(original _ (by decide)).trans core.profile.next,
    ?_,pointers,(original _ (by decide)).trans data.prepared.common,?_,?_,?_⟩
  · exact (res.regs 105 (by unfold MoveBank.tracked;decide)).trans
      (launch.entry.count.trans (congrArg Nat.cast res.length.symm))
  · exact (regs 231 (by unfold MoveBank.tracked;decide) (by decide)).trans h.computed.moveOne.height
  · exact (regs 110 (by unfold MoveBank.tracked;decide) (by decide)).trans h.saved.grid
  · exact (regs 111 (by unfold MoveBank.tracked;decide) (by decide)).trans h.saved.length
  · intro i
    have endGrid : gridBase a m n + 2*GridRAM.count m n (Grid.entryBits B) = d := rfl
    have len := i.isLt.trans_eq (GridRAM.pack_length _)
    change i.val < 2*(GridRAM.output B).length at len
    rw [GridRAM.output_length] at len
    exact (safe _ (by omega) (by change gridBase a m n + i.val < output A x a; omega)).trans (core.table i)
  · intro i
    have len := i.isLt.trans_eq (CVPRelease.Input.fields_length _ _)
    unfold CVPRelease.Input.fieldCount at len
    exact (safe (d + i.val) (by omega) (by omega)).trans (data.fields i)
  · rw [pointers.matrix,Int.toNat_natCast]
    intro i j
    have index := Edge.flat_bound i j
    exact (safe _ (by omega) (by omega)).trans (data.prepared.matrix t 0 i j)
  · rw [pointers.rhs,Int.toNat_natCast]
    intro i
    unfold CanonRows.target
    exact (safe _ (by omega) (by omega)).trans (data.prepared.left i)
  · rw [pointers.zero,Int.toNat_natCast]
    intro i
    exact (safe _ (by omega) (by omega)).trans (data.clean _ (Nat.le_add_right ..))

#print axioms physical
end CVPRelease.GridInput
