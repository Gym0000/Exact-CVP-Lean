import ExactCVP.ReleaseTurnWinnerMemory

/-! # Exact physical paths on both sides of the scorer -/
namespace CVPRelease.TurnWinner

open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Algorithm.Structured (Op SameOutside)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun Observed)
open Spec (Basis)
open ScoreRAM (Traced scoreWidth score_bits)
open ScoreFold (Reply Row Inputs Candidate Winner one_fits)
open CVPBase.Distance (key)

variable {m n w p q : ℕ} {W : Window} {B : Basis m n} {t : Fin m → ℚ}
  {s u : Memory} {old : Reply n} {x z : Row n}

theorem Incumbent.words (h : Incumbent W.hi w B t old s)
    (d : Data W.hi w p q B t s) (wide : scoreWidth w m n ≤ (W.env 0).width) :
    bits (s 169) ≤ (W.env 0).width ∧ bits (s 170) ≤ (W.env 0).width ∧
    bits (s 171) ≤ (W.env 0).width := by
  rw [h.tag,h.ptr,h.val]
  cases old with
  | none => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | some r =>
    have row := h.row r rfl
    exact ⟨one_fits d.room,address_word ((Nat.le_add_right ..).trans row.finish),
      (score_bits d.hx d.hv row.fit).trans wide⟩

theorem header_safe (h : Args W.hi w p q B t z s) (inc : Incumbent W.hi w B t old s)
    (wide : scoreWidth w m n ≤ (W.env 0).width) (saved : bits (s 220) ≤ (W.env 0).width) :
    safeBlock W headerOps s := by
  have room := h.data.room
  have one : 1 ≤ (W.env 0).width := one_fits room
  have := h.data.xEnd
  have := h.data.vEnd
  have := h.row.finish
  have rows : bits (s 165) ≤ (W.env 0).width := by
    rw [h.data.rows]; exact address_word (by omega)
  have cols : bits (s 166) ≤ (W.env 0).width := by
    rw [h.data.cols]; exact address_word (by omega)
  have matrix : bits (s 167) ≤ (W.env 0).width := by
    rw [h.data.matrix]; exact address_word (by omega)
  have target : bits (s 168) ≤ (W.env 0).width := by
    rw [h.data.target]; exact address_word (by omega)
  have ptr : bits (s 217) ≤ (W.env 0).width := by
    rw [h.ptr]; exact address_word (by omega)
  obtain ⟨tag,r,k⟩ := inc.words h.data wide
  simp [headerOps,safeBlock,safeOp,lower,Op.instruction,Op.eval,memoryAddresses,operands,
    Finsupp.update_apply,rows,cols,matrix,target,ptr,tag,r,k,saved]
  omega

/-- Register 214 names the argument even when the incumbent is absent and
the copy to 217 consequently sets that register to zero. -/
theorem header_exact (h : Args W.hi w p q B t z s) (inc : Incumbent W.hi w B t old s)
    (wide : scoreWidth w m n ≤ (W.env 0).width) (saved : bits (s 220) ≤ (W.env 0).width) :
    ∃ u, Traced W (block headerOps) s u 10 headerWrites (List.replicate 10 none) ∧
      Inputs W p q w B t u ∧ Winner W w B t old u ∧ Candidate W w (some z) u ∧
      u 209 = s 220 ∧ u 214 = s 217 := by
  have wr : writesIn headerWrites headerOps s := by
    simp [headerOps,writesIn,lower,Op.writeAddress,headerWrites]
  have path := ExactRun.ofBlock headerOps (header_safe h inc wide saved) wr
  let u := evalBlock headerOps s
  have copied : u 215 = 1 ∧ u 209 = s 220 ∧ u 214 = s 217 ∧ u 210 = s 165 ∧
      u 211 = s 166 ∧ u 212 = s 167 ∧ u 213 = s 168 ∧ u 216 = s 169 ∧
      u 217 = s 170 ∧ u 218 = s 171 := by
    simp [u,headerOps,evalBlock,lower,Op.eval,Finsupp.update_apply]
  obtain ⟨one,save,ptr,rows,cols,matrix,target,tag,r,k⟩ := copied
  have fr : SameOutside writes s u :=
    path.frame.mono (Finset.subset_union_left.trans Finset.subset_union_left)
  have d := h.data.frame fr
  have inputs : Inputs W p q w B t u :=
    ⟨le_trans (by decide : 258 ≤ 265) d.xHigh,le_trans (by decide : 258 ≤ 265) d.vHigh,
      d.xEnd,d.vEnd,rows.trans h.data.rows,cols.trans h.data.cols,matrix.trans h.data.matrix,
      target.trans h.data.target,d.xs,d.vs,d.hx,d.hv⟩
  refine ⟨u,⟨path,rfl,Observed.ops _ (by simp [headerOps,lower]) rfl⟩,inputs,?_,
    Candidate.present one (ptr.trans h.ptr) ((preserve_row h.row fr).located rfl) h.row.fit,save,ptr⟩
  cases old with
  | none => exact Winner.empty (tag.trans inc.tag)
  | some x =>
    have row := inc.row x rfl
    exact Winner.present inputs (tag.trans inc.tag) (r.trans inc.ptr) (k.trans inc.val)
      ((preserve_row row fr).located rfl) row.fit

/-- All sources of the final five operations have survived the scorer.
The charge for the restore uses the *saved* signed value. -/
theorem commit_exact (room : 256 < W.hi) (on : s 215 = 1)
    (win : Winner W w B t (some x) s) (free : s 225 = (W.hi : ℤ))
    (wide : scoreWidth w m n ≤ (W.env 0).width) (saved : bits (s 209) ≤ (W.env 0).width) :
    ∃ u, Traced W (block commitOps) s u 5 commitWrites (List.replicate 5 none) ∧
      u 169 = 1 ∧ u 170 = (x.1 : ℤ) ∧ u 171 = key B t x.2 ∧
      u 212 = (W.hi : ℤ) ∧ u 220 = s 209 := by
  have tag : s 216 = 1 := win.tag
  obtain ⟨ptr,val⟩ := win.payload x rfl
  obtain ⟨loc,fit⟩ := win.valid x rfl
  have one : 1 ≤ (W.env 0).width := one_fits room
  have addr : bits (s 217) ≤ (W.env 0).width := by
    rw [ptr]; exact address_word ((Nat.le_add_right ..).trans loc.finish)
  have bound : bits (s 218) ≤ (W.env 0).width := val.symm ▸ fit.trans wide
  have front : bits (s 225) ≤ (W.env 0).width := by rw [free]; exact address_word le_rfl
  have safe : safeBlock W commitOps s := by
    simp [commitOps,safeBlock,safeOp,lower,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,tag,on,addr,bound,front,saved]
    omega
  have wr : writesIn commitWrites commitOps s := by
    simp [commitOps,writesIn,lower,Op.writeAddress,commitWrites,initWrites]
  refine ⟨_,⟨ExactRun.ofBlock commitOps safe wr,rfl,
    Observed.ops _ (by simp [commitOps,lower]) rfl⟩,?_⟩
  simp [commitOps,evalBlock,lower,Op.eval,Finsupp.update_apply,tag,ptr,val,on,free]

#print axioms Incumbent.words
#print axioms header_safe
#print axioms header_exact
#print axioms commit_exact

end CVPRelease.TurnWinner
