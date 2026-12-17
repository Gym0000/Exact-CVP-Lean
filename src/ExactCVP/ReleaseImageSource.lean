import ExactCVP.ReleaseImage
import ExactCVP.ReleaseTrialStock

/-! # The live trial data after the one-time cache and after each round push -/
namespace CVPRelease.ReleaseImage
open LinftySVP.Algorithm (Program State Memory bits)
open CVP.Parameters (Schedule Cost Fits HasRate alpha cold hot table labels)
open Spec (Basis Coeff cvpBits)
open RoundImage (Branches Core Body)
open RoundStart (core capacity baseWidth)
open Greedy (replay Tapes)
open TrialStock (Stock atReg)
open CanonRows (nextFree)
open RSA.RAM.Lib (WordsAt)

variable {m n F w G pc inc : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {z s : State} {P Z : Program}
    {T : ℕ → ℕ} {growth : TrialFold.Fees} {body : Body}

abbrev current (A : Basis m n) (x : Tapes n) := (replay A x n).basis

structure Source (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (z : State) : Prop where
  stock : Stock c A t x us (atReg z.mem 226) z.mem
  ready : RoundStart.Ready c A t x us z

theorem source (main : Regime.main c n = true) (full : LinearIndependent ℚ A.col)
    (h : RoundStart.Ready c A t x us z) : Source c A t x us z := by
  obtain ⟨s,_,_,first,_,_,out,_⟩ := h.previous
  refine ⟨?_,h⟩
  rw [TrialStock.atReg_eq out.cols]
  refine TrialStock.of_frame first main full ⟨?_,fun i lo hi => out.high i (by omega) hi⟩
  intro i h
  unfold TrialStock.Live at h
  exact out.low i (by unfold ColdCache.held;omega) (by omega)

namespace Source
variable (h : Source c A t x us z)
include h

theorem tower :
    let v := z.mem
    265 ≤ atReg v 239 ∧ atReg v 239 + CVPRelease.Input.fieldCount m n ≤ atReg v 212 ∧
      atReg v 221 + m*n ≤ atReg v 212 ∧ atReg v 222 + m ≤ atReg v 212 ∧
      atReg v 224 + us.length*n ≤ atReg v 212 ∧
      atReg v 224 + atReg v 127*n ≤ atReg v 212 ∧
      265 ≤ atReg v 226 ∧ atReg v 226 + (n+1)*m ≤ atReg v 212 ∧
      265 ≤ atReg v 227 ∧ atReg v 227 + CacheRAM.cells n ≤ atReg v 212 := by
  intro v
  obtain ⟨_,_,wire,mx,tg,zero,moves,short,low,up,ds⟩ := h.stock.layout
  obtain ⟨hi,_,endp,cache,_⟩ := h.ready.addresses
  have fit := h.stock.moves.room
  have scale : (n+1)*m = m*n+m := by ring
  change 265 ≤ atReg z.mem 226 at hi
  change atReg z.mem 226 + 2*(m*n+m) = atReg z.mem 227 at endp
  change atReg z.mem 227 + CacheRAM.cells n = atReg z.mem 212 at cache
  unfold v
  omega

theorem positive : 0 < n := lt_of_lt_of_le (by decide) (Regime.runs_iff.mp h.stock.main).rank

theorem independent : LinearIndependent ℚ (current A x).col :=
  (Greedy.replay_represents A x h.stock.full n).independent

theorem cols : z.mem 226 = (atReg z.mem 226:ℤ) := by
  obtain ⟨_,_,_,_,_,_,r,_⟩ := h.ready.previous
  rw [TrialStock.atReg_eq r.cols];exact r.cols

theorem addr : z.mem 227 = (atReg z.mem 227:ℤ) := by
  rw [TrialStock.atReg_eq h.ready.cache.1];exact h.ready.cache.1

theorem movement : atReg z.mem 224 = nextFree (atReg z.mem 239) m n :=
  TrialStock.atReg_eq h.stock.canonical.pointers.next

theorem old (e : RoundStack.Start P (core c A t x z Z T w G growth) body pc F inc s) :
    let p := atReg z.mem 239
    let B := current A x
    WordsAt s.mem p (CVPRelease.Input.fields B t) ∧
    HotSetup.Rows p (F+38) m us s.mem ∧
    HotPair.Scoring B t (F+38) s.mem := by
  intro p B
  have layout := h.stock.layout
  obtain ⟨hp,he,mx,tg,rows,_⟩ := h.tower
  have le : atReg z.mem 212 ≤ F := e.floor
  have prior : ListHeaders.Retained (atReg z.mem 212) z.mem s.mem := e.high
  have wire : WordsAt s.mem p (CVPRelease.Input.fields B t) := by
    intro j
    have len : j.val < CVPRelease.Input.fieldCount m n :=
      j.isLt.trans_eq (CVPRelease.Input.fields_length B t)
    exact (prior (p+j.val) (by unfold p;omega) (by unfold p;omega)).trans
      (h.stock.canonical.fields j)
  have score := h.stock.canonical.score
  have sc : HotPair.Scoring B t (atReg z.mem 212) z.mem :=
    ⟨h.stock.base_signed _ (by unfold TrialStock.Base;decide),
      h.stock.base_signed _ (by unfold TrialStock.Base;decide),layout.matrix.1,
      layout.target.1,mx,tg,score.2.2.1,score.2.2.2⟩
  have lo := layout.moves.1
  have moved := ListHeaders.Retained.table (u:=s) prior lo rows h.stock.moves.rows
  have rt : HotSetup.Rows p (F+38) m us s.mem := by
    rw [h.movement] at lo rows moved
    exact ⟨by unfold p;omega,by unfold p;omega,
      (e.fixed _ (by unfold RoundImage.fixed;decide)).trans h.stock.canonical.pointers.next,
      (e.fixed _ (by unfold RoundImage.fixed;decide)).trans h.stock.moves.full,moved⟩
  exact ⟨wire,rt,sc.keep (le.trans (Nat.le_add_right ..))
    (e.fixed _ (by unfold RoundImage.fixed;decide)) (e.fixed _ (by unfold RoundImage.fixed;decide)) prior⟩

end Source

#print axioms source
#print axioms Source.tower
#print axioms Source.cols
#print axioms Source.addr
#print axioms Source.old
end CVPRelease.ReleaseImage
