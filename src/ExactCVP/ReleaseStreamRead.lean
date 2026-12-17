import ExactCVP.ReleaseStreamGate

/-! # Actual memory at the end of the common movement stage -/
namespace CVPRelease.StreamGate
open LinftySVP.Algorithm (State Memory Program)
open CVP.Parameters (Schedule)
open Spec (Basis Coeff cvpBits)
open FlagLayout (Bases)
open Greedy (replay Tapes)
open GramRebase (current stageWidth)
open BasisGrid (gridBase rowBase fieldBase)
open CountGate (output)
open CanonGate (start)
open MoveLimits (count height)
open FlagBank (Before)
open Edge (TableAt)
open RSA.RAM.Lib (WordsAt)

def gridRead (v : Memory) :=
  (List.range (v 111).toNat).map (GridRAM.pairValue v (v 110).toNat)

def samples (n : ℕ) (v : Memory) := MoveStream.read v n (v 224).toNat (v 105).toNat

def read (m n : ℕ) (v : Memory) :=
  (GreedyMachine.read m n v,gridRead v,samples n v)

variable {m n : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {s v r z : State} {a : Bases} {c : Schedule} {us : List (Coeff n)}

structure MemoryAt (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (a : Bases) (z : Memory) : Prop where
  high : 258 ≤ a.cols
  head : FlagLayout.Header c (cvpBits A t).length m n (Twice.inputDen A t) a n z
  columns : TableAt z a.cols (current A t x n)
  change : TableAt z a.change (replay A x n).change
  base : z 110 = (gridBase a m n:ℤ)
  gridN : z 111 = (GridRAM.count m n (Grid.entryBits (replay A x n).basis):ℤ)
  entryBits : z 112 = (Grid.entryBits (replay A x n).basis:ℤ)
  grid : gridRead z = GridSolve.widths (replay A x n).basis
  ptr : z 224 = (output A x a:ℤ)
  length : z 105 = (us.length:ℤ)
  rows : TableAt z (output A x a) us.get
  free : ∃ f : ℕ, z 212 = (f:ℤ) ∧ Guest.Clean f z ∧
    f.size ≤ StreamCharge.cap c n (cvpBits A t).length

theorem memory (full : LinearIndependent ℚ A.col) (hn : 0 < n) (ready : Ready c A t x us z) :
    ∃ a, MemoryAt c A t x us a z.mem := by
  obtain ⟨a,r,launch,res⟩ := ready
  obtain ⟨s,v,h,fr⟩ := launch.previous
  obtain ⟨b,y,core,data⟩ := h.before.built
  let g := Grid.entryBits (replay A x n).basis
  let o := output A x a
  have regs (i : ℕ) (track : MoveBank.tracked i) (i' : i ≠ 105) : z.mem i = v.mem i :=
    (res.regs _ track).trans (MoveLaunch.untouched fr (.inr ⟨track,i'⟩))
  have held : FlagBank.Reserved s.mem z.mem := fun i lo hi =>
    (regs i (by unfold MoveBank.tracked;omega) (by omega)).trans
      (MoveControl.preserve h.keep i (by omega))
  have saved (i : ℕ) (lo : 258 ≤ i) (hi : i < o) (avoid : i ≠ rowBase a m n-1) :
      z.mem i = s.mem i :=
    (res.old _ lo hi avoid).trans ((MoveLaunch.untouched fr (.inl (by omega))).trans
      (MoveControl.preserve h.keep i (by omega)))
  obtain ⟨_,rows,_,_,_,inc⟩ := MoveLimits.locations h.before
  have loc := BasisGrid.rowBase_eq a m n
  have below : Before a.free s.mem z.mem := fun i lo hi => saved i lo (by unfold o;omega) (by omega)
  have lay := h.before.layout
  have high := lay.colsHigh
  have base : z.mem 110 = (gridBase a m n:ℤ) :=
    (regs 110 (by unfold MoveBank.tracked; decide) (by decide)).trans h.saved.grid
  have num : z.mem 111 = (GridRAM.count m n g:ℤ) :=
    (regs 111 (by unfold MoveBank.tracked; decide) (by decide)).trans h.saved.length
  have nreg : r.mem 105 = (count A x c:ℤ) := launch.entry.count
  refine ⟨a,high,FlagBank.header core.header held,?_,?_,base,num,
    (regs 112 (by unfold MoveBank.tracked; decide) (by decide)).trans h.saved.width,?_,
    (regs 224 (by unfold MoveBank.tracked; decide) (by decide)).trans
      ((MoveControl.preserve h.keep 224 (by decide)).trans data.pointers.next),
    (res.regs _ (by unfold MoveBank.tracked; decide)).trans
      (nreg.trans (congrArg Nat.cast res.length.symm)),res.table,?_⟩
  · exact FlagBank.table h.before.original.columns high
      ((Nat.add_le_add_left (Nat.le_add_right ..) _).trans (lay.matrix.trans ((Nat.le_add_right ..).trans lay.transformation)))
      below
  · exact FlagBank.table h.before.original.change lay.changeHigh lay.transformation below
  · have earlier : gridBase a m n ≤ start A x a := Nat.le_add_right ..
    have beforeGrid : rowBase a m n ≤ gridBase a m n := by
      have := BasisGrid.rows_end a m n
      have := BasisGrid.unit_start a m n
      have := BasisGrid.unit_end a m n
      rw [BasisGrid.gridBase_eq]
      omega
    have highGrid := BasisGrid.grid_high lay
    rw [gridRead,base,num,Int.toNat_natCast,Int.toNat_natCast]
    have decode : (List.range (GridRAM.count m n g)).map (GridRAM.pairValue s.mem (gridBase a m n)) =
        GridSolve.widths (replay A x n).basis := by
      have mem := core.table
      change _ = (GridRAM.output (replay A x n).basis).map GridSolve.decode
      refine List.ext_getElem ?_ ?_
      · rw [List.length_map,List.length_range,List.length_map]
        exact (GridRAM.output_length _).symm
      intro i hi hj
      rw [List.length_map,List.length_range] at hi
      have idx : i < (GridRAM.output (replay A x n).basis).length := by
        rw [GridRAM.output_length];exact hi
      have pair := (GridRAM.pack_iff (GridRAM.output (replay A x n).basis)).mp mem i idx
      rw [List.getElem_map,List.getElem_range,List.getElem_map,GridSolve.decode_eq,
        GridRAM.pairValue,pair.1,pair.2]
      simp
    rw [← decode]
    apply List.map_congr_left
    intro j hj
    have lt := List.mem_range.mp hj
    have top : gridBase a m n + 2*GridRAM.count m n g ≤ o := inc
    unfold GridRAM.pairValue
    rw [saved _ (by omega) (by omega) (by omega),saved _ (by omega) (by omega) (by omega)]
  · obtain ⟨f,ptr,_,endAt,clean⟩ := res.high
    exact ⟨f,ptr,clean,(Nat.size_le_size (endAt.trans (le_max_left ..))).trans
      (StreamCharge.size full launch).2⟩

#print axioms read
#print axioms memory
end CVPRelease.StreamGate
