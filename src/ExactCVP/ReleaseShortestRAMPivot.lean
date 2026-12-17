import ExactCVP.ReleaseShortestRAMContract

/-! Direct composition with the existing source scan. No copying, conversion,
or additional instruction separates the two fragments. -/

namespace CVPRelease.ShortestRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)
open ScoreRAM

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion (magnitude requiredWidth)
open Spec (Basis Coeff)
open SVPBoost (Tape)

variable {W : Window} {s y : LinftySVP.Algorithm.Memory} {m n p q a out w L : ℕ} {e : ℚ}
  {X : IntTable m n} {xs : Tape n} {Q : Basis m n} {pos : 0 < n}
  {P : LinftySVP.Algorithm.Program} {x : LinftySVP.Algorithm.State}

/-- Readiness of the downstream Pivot source port. The two other addresses
are caller choices. They are preserved throughout the selector. -/
theorem Result.loaded (r : Result p q a out w Q X e pos xs y)
    (buf : Buffers W p q a out m n xs.length)
    (fr : SameOutside (writes a out n xs.length) s y)
    (l : Impl.ReduceBasis.Completion.Layout W (Pivot.active (SVPBoost.select Q pos Greedy.tie xs)))
    (sep : a+(n+xs.length)*n ≤ l.vec) (vec : s 51 = l.vec) (mat : s 52 = l.mat) :
    Pivot.Scan.Loaded l (source a X pos xs) y := by
  have := buf.zHigh
  have := buf.outHigh
  refine ⟨?_,?_,r.rank,(fr 51 (by rw [mem_writes]; omega)).trans vec,
    (fr 52 (by rw [mem_writes]; omega)).trans mat,r.ptr,r.selected⟩
  · unfold source
    omega
  · rw [source, Nat.add_assoc]
    exact (Nat.add_le_add_left (Edge.row_end _ _) _).trans sep

/-- The selected vector in the returned memory is exactly the argument
of the reference change of coordinates at this step. -/
theorem advance_eq {d : ℕ} (state : CVPBase.LLLState m d) (i : Fin d)
    {B : IntTable m (d-i.val)} {answers : Tape (d-i.val)}
    (r : Result p q a out w (Projector.image state.basis i.val) B e (SVPBoost.remaining i.isLt)
      answers y) :
    Greedy.advance state i answers =
      FlagStep.accumulate state i (Pivot.pivot (Edge.rowView y (y 53).toNat (d-i.val))) := by
  rw [r.read]
  rfl

/-- Optional combined placement. The width of the Pivot call is a separate
cost obligation. The choice contract itself needs no Pivot buffer. -/
def withPivot : Text := .seq text Pivot.Scan.program

theorem placed_with_pivot (pos : 0 < n) (clear : Cleared Q X e) (full : LinearIndependent ℚ Q.col)
    (h : Input p q a out X xs x.mem) (buf : Buffers W p q a out m n xs.length)
    (hw : measured x.mem p q a m n xs.length ≤ w) (wide : scoreWidth w m n + 1 ≤ (W.env 0).width)
    (l : Impl.ReduceBasis.Completion.Layout W (Pivot.active (SVPBoost.select Q pos Greedy.tie xs)))
    (sep : a+(n+xs.length)*n ≤ l.vec) (vec : x.mem 51 = l.vec) (mat : x.mem 52 = l.mat)
    (pivotWidth : requiredWidth n (magnitude (SVPBoost.select Q pos Greedy.tie xs)) ≤ (W.env 0).width)
    (live : x.halted = false) (code : At P x.pc (fragment ctl (lowered withPivot) x.pc))
    (limit : x.pc+(lowered withPivot).size ≤ L) :
    let z := SVPBoost.select Q pos Greedy.tie xs
    let area := writes a out n xs.length ∪ Pivot.Scan.footprint l.vec l.mat (Pivot.active z)
    ∃ (mid final : LinftySVP.Algorithm.State) (j : ℕ),
      mid.pc = x.pc+87 ∧ Result p q a out w Q X e pos xs mid.mem ∧
      Span W L P x mid (ticks m n xs.length) ∧
      final.pc = x.pc+(lowered withPivot).size ∧ final.halted = false ∧
      Span W L P x final (ticks m n xs.length+j) ∧
      j ≤ 14*n+8 + C5.arithmeticFee (C5.zwidth z) ∧
      final.time ≤ x.time + W.unit L *
        (budget m n xs.length + (14*n+8 + C5.arithmeticFee (C5.zwidth z))) ∧
      WritePrefix P x (ticks m n xs.length+j) area ∧ SameOutside area x.mem final.mem ∧
      final.mem 53 = source a X pos xs ∧ RowAt final.mem (source a X pos xs) z ∧
      Pivot.readPivot n final.mem = Pivot.pivot z := by
  intro z area
  have len : (lowered withPivot).size = 87 + (lowered Pivot.Scan.program).size := rfl
  rw [len] at limit
  obtain ⟨mid, pc, running, result, first, _, pre, frame, _, _⟩ :=
    placed pos clear full h buf hw wide live (P := P) code.first (L := L) (by omega)
  have loaded := result.loaded buf frame l sep vec mat
  have next : At P mid.pc (fragment ctl (lowered Pivot.Scan.program) mid.pc) := by
    rw [pc]
    exact code.second
  obtain ⟨final,j,exitPC,alive,second,cost,_,pre',frame',words,ports,stored⟩ :=
    Pivot.placed_from_source loaded pivotWidth P mid rfl running next L (by omega)
  have joined := first.join second
  refine ⟨mid,final,j,pc,result,first,?_,alive,joined,cost,?_,?_,?_,words.1,words.2,
    Pivot.readPivot_eq ports stored⟩
  · rw [exitPC,pc,len,Nat.add_assoc]
  · exact joined.time.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.add_le_add (rate ..) cost)) _)
  · exact writePrefix_append first.run (writePrefix_mono pre Finset.subset_union_left)
      (writePrefix_mono pre' Finset.subset_union_right)
  · exact (frame.mono Finset.subset_union_left).trans (frame'.mono Finset.subset_union_right)

#print axioms withPivot
#print axioms Result.loaded
#print axioms advance_eq
#print axioms placed_with_pivot

end CVPRelease.ShortestRAM
