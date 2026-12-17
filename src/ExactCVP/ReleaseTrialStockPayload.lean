import ExactCVP.ReleaseTrialStockPairs

/-! # Widths of the remaining physical input blocks -/

namespace CVPRelease.TrialStock

open LinftySVP.Algorithm (Memory State Program)
open RSA.RAM.Lib (WordsAt)
open CVP.Parameters (Schedule Cost Fits HasRate cold hot labels)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open Edge (TableAt RowAt)
open TrialTable (coldPairs hotPairs copies total)
open GridSwitch (upperBase next)

variable {m n F X : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {s : State} {u v : Memory}

open LinftySVP.Algorithm (bits)
open InputBounds (W)
open ScoreRAM (clearedX clearedV)
variable {S : Program} {U : Cost} {p a b w : ℕ}

/-- Only words in this half-open interval are constrained. -/
def Block (v : Memory) (p a w : ℕ) : Prop := ∀ j < a, bits (v (p+j)) ≤ w

theorem Block.join (l : Block v p a w) (r : Block v (p+a) b w) : Block v p (a+b) w := by
  intro j hj
  rcases lt_or_ge j a with h|h
  · exact l j h
  · rw [show p+j = p+a+(j-a) by omega]
    exact r _ (by omega)

theorem row_block {y : Coeff n} (data : RowAt v p y) (small : Edge.Fits w y) :
    Block v p n w := by
  intro j hj
  exact (congrArg bits (data ⟨j,hj⟩)).le.trans (small ⟨j,hj⟩)

theorem table_block {Y : Split.IntTable m n} (data : TableAt v p Y)
    (small : Edge.FitsTable w Y) : Block v p (m*n) w := by
  intro j hj
  let k : Fin (m*n) := ⟨j,hj⟩
  have eq := Edge.flat_index k
  have le := row_block (data k.divNat) (small k.divNat) _ k.modNat.isLt
  rw [Nat.add_assoc,eq] at le
  exact le

/-- Sample support is needed for a width bound on the coefficients
themselves. Both counts and all addresses were bounded without it. -/
def Sampled (B : Basis m n) (c : Schedule) (S : Program) (U : Cost)
    (us : List (Coeff n)) : Prop :=
  us ∈ (ForestInput.moving B RecPlan.fair (NetCall.service S U) c 4).support

namespace Stock
variable (h : Stock c A t x us F v)
include h

theorem inputs : InputBounds.BeforeTables A t (replay A x n) (cvpBits A t).length n :=
  let inp := InputBounds.input h.full t
  inp.beforeTables (inp.state x n)

theorem cleared :
    let w := width n (cvpBits A t).length
    Edge.FitsTable w (clearedX (replay A x n).basis t) ∧
    Edge.Fits w (clearedV (replay A x n).basis t) := by
  obtain ⟨mat,rhs⟩ := ScoreRAM.cleared_bits (replay A x n).basis t 0
  have le : ScoreRAM.wireWidth (replay A x n).basis t 0 ≤ width n (cvpBits A t).length := by
    rw [ScoreRAM.wireWidth,max_eq_left (Nat.zero_le _)]
    exact (Nat.mul_le_mul_left 2 h.wire).trans (room ..).wire
  exact ⟨fun i j => (mat i j).trans le,fun i => (rhs i).trans le⟩

theorem columns :
    Block v (atReg v 244) (n*m+m) (width n (cvpBits A t).length) := by
  have small := GramRebase.stage_small t x h.full n
  obtain ⟨mat,rhs⟩ := GramRAM.packed_iff.mp h.canonical.packed
  have le := (room n (cvpBits A t).length).stage
  exact (table_block mat (fun i j => (small.1 i j).trans le)).join
    (row_block rhs (fun i => (small.2 i).trans le))

theorem transform :
    Block v (atReg v 245) (n*n) (width n (cvpBits A t).length) := by
  apply table_block h.canonical.change
  intro i j
  have le := (room n (cvpBits A t).length).wire
  exact (h.inputs.state.changeSize i j).trans (by omega)

theorem fields :
    Block v (atReg v 239) (Input.fieldCount m n) (width n (cvpBits A t).length) := by
  intro j hj
  rw [← Input.fields_length (replay A x n).basis t] at hj
  have eq := h.canonical.fields ⟨j,hj⟩
  change v (atReg v 239 + j) = _ at eq
  rw [eq]
  have hw : bits ((Input.fields (replay A x n).basis t).get ⟨j,hj⟩) ≤
      (cvpBits (replay A x n).basis t).length := Input.field_width (List.get_mem ..)
  have := (room n (cvpBits A t).length).wire
  exact (hw.trans h.wire).trans (by omega)

theorem scores :
    let w := width n (cvpBits A t).length
    Block v (atReg v 221) (m*n) w ∧ Block v (atReg v 222) m w ∧ Block v (atReg v 223) m w := by
  obtain ⟨_,_,mat,rhs⟩ := h.canonical.score
  exact ⟨table_block mat h.cleared.1,row_block rhs h.cleared.2,
    row_block h.canonical.zeros (fun _ => Nat.zero_le _)⟩

theorem samples (support : Sampled (replay A x n).basis c S U us) :
    Edge.FitsTable (width n (cvpBits A t).length) us.get ∧
    Block v (atReg v 224) (atReg v 105*n) (width n (cvpBits A t).length) ∧
    Block v (atReg v 224) (atReg v 127*n) (width n (cvpBits A t).length) := by
  have each := (h.inputs.movement.moving (S := S) (U := U) c support).2
  have data : Edge.FitsTable (width n (cvpBits A t).length) us.get := by
    intro i j
    have le := (room n (cvpBits A t).length).wire
    exact ((each _ (List.mem_cons_of_mem _ (List.get_mem us i))).1 j).trans (by omega)
  have all := table_block h.moves.rows data
  rw [atReg_eq h.moves.full]
  exact ⟨data,all,fun _ hj => all _ (hj.trans_le (Nat.mul_le_mul_right _ h.moves.short.2.2))⟩

/-- Interface to the winner fold once its four physical header words
have actually been written. No value at 165 through 168 is inferred
from the trial entry. -/
theorem winner {G : ℕ} (ge : F ≤ G) (rows : v 165 = v 241) (cols : v 166 = v 240)
    (matrix : v 167 = v 221) (rhs : v 168 = v 222) :
    TurnWinner.Data G (width n (cvpBits A t).length) (atReg v 221) (atReg v 222)
      (replay A x n).basis t v := by
  obtain ⟨_,_,mat,target⟩ := h.canonical.score
  have a := h.layout.matrix
  have b := h.layout.target
  have e := (h.layout.range 223 (by unfold Base; decide)).2
  exact ⟨a.1,b.1,by omega,by omega,rows.trans h.canonical.rows,cols.trans h.canonical.rank,
    matrix.trans (signed h.canonical.pointers.matrix),rhs.trans (signed h.canonical.pointers.rhs),
    mat,target,h.cleared.1,h.cleared.2⟩

end Stock

#print axioms table_block
#print axioms Stock.inputs
#print axioms Stock.cleared
#print axioms Stock.columns
#print axioms Stock.transform
#print axioms Stock.fields
#print axioms Stock.scores
#print axioms Stock.samples
#print axioms Stock.winner

end CVPRelease.TrialStock
