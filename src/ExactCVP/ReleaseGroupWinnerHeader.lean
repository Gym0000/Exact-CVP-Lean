import ExactCVP.ReleaseGroupWinnerMemory

/-! # Paid entry to the 48-command update -/

namespace CVPRelease.GroupWinner

open CVP.Parameters (Schedule)
open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Algorithm.Structured (Op SameOutside)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun Observed)
open Spec (Basis)
open ScoreRAM (Traced scoreWidth score_bits)
open ScoreFold (Reply Row Inputs Candidate Winner one_fits)

variable {m n w p q j i v : ℕ} {W : Window} {B : Basis m n} {t : Fin m → ℚ}
  {s u : Memory} {old : Reply n} {z : Row n} {c : Schedule}

theorem Incumbent.words (h : Incumbent W.hi w B t old s)
    (d : Data W.hi w p q B t s) (wide : scoreWidth w m n ≤ (W.env 0).width) :
    bits (s 183) ≤ (W.env 0).width ∧ bits (s 184) ≤ (W.env 0).width ∧
    bits (s 185) ≤ (W.env 0).width := by
  cases old with
  | none =>
    obtain ⟨f,a,k⟩ := h
    rw [f,a,k]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | some x =>
    obtain ⟨f,a,k,row⟩ := h
    rw [f,a,k]
    exact ⟨one_fits d.room, address_word ((Nat.le_add_right ..).trans row.finish),
      (score_bits d.hx d.hv row.fit).trans wide⟩

theorem header_safe (h : Args c W.hi w p q v j i B t z s)
    (inc : Incumbent W.hi w B t old s) (wide : scoreWidth w m n ≤ (W.env 0).width) :
    safeBlock W headerOps s := by
  have room := h.data.room
  have one : 1 ≤ (W.env 0).width := one_fits room
  have xm := h.data.xEnd
  have vm := h.data.vEnd
  have zm := h.row.finish
  have rows : bits (s 165) ≤ (W.env 0).width := by
    rw [h.data.rows]
    exact address_word (by omega)
  have cols : bits (s 174) ≤ (W.env 0).width := by
    rw [h.data.cols]
    exact address_word (by omega)
  have matrix : bits (s 181) ≤ (W.env 0).width := by
    rw [h.data.matrix]
    exact address_word (by omega)
  have target : bits (s 182) ≤ (W.env 0).width := by
    rw [h.data.target]
    exact address_word (by omega)
  obtain ⟨f,a,k⟩ := inc.words h.data wide
  simp [headerOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, memoryAddresses,
    operands, Finsupp.update_apply, rows, cols, matrix, target, f, a, k]
  omega

/-- The header has a tight frame so the actual argument 214 survives it. -/
theorem header_exact (h : Args c W.hi w p q v j i B t z s)
    (inc : Incumbent W.hi w B t old s) (wide : scoreWidth w m n ≤ (W.env 0).width) :
    ∃ u, Traced W (block headerOps) s u 8 headerWrites (List.replicate 8 none) ∧
      Inputs W p q w B t u ∧ Winner W w B t old u ∧ Candidate W w (some z) u := by
  have wr : writesIn headerWrites headerOps s := by
    simp [headerOps, writesIn, lower, Op.writeAddress, headerWrites]
  have path := ExactRun.ofBlock headerOps (header_safe h inc wide) wr
  let u := evalBlock headerOps s
  have copied : u 215 = 1 ∧ u 210 = s 165 ∧ u 211 = s 174 ∧ u 212 = s 181 ∧
      u 213 = s 182 ∧ u 216 = s 183 ∧ u 217 = s 184 ∧ u 218 = s 185 := by
    simp [u, headerOps, evalBlock, lower, Op.eval, Finsupp.update_apply]
  obtain ⟨one,rows,cols,matrix,target,tag,ptr,val⟩ := copied
  have fr : SameOutside writes s u :=
    path.frame.mono (Finset.subset_union_left.trans Finset.subset_union_left)
  have d := h.data.frame fr
  have inputs : Inputs W p q w B t u :=
    ⟨le_trans (by decide : 258 ≤ 265) d.xHigh, le_trans (by decide : 258 ≤ 265) d.vHigh,
      d.xEnd, d.vEnd, rows.trans h.data.rows, cols.trans h.data.cols, matrix.trans h.data.matrix,
      target.trans h.data.target, d.xs, d.vs, d.hx, d.hv⟩
  refine ⟨u, ⟨path, rfl, Observed.ops _ (by simp [headerOps, lower]) rfl⟩, inputs, ?_,
    Candidate.present one ((path.frame 214 (by decide)).trans h.ptr)
      ((h.row.frame fr).located rfl) h.row.fit⟩
  cases old with
  | none => exact Winner.empty (tag.trans inc.1)
  | some x =>
    obtain ⟨on,r,k,row⟩ := inc
    exact Winner.present inputs (tag.trans on) (ptr.trans r) (val.trans k)
      ((row.frame fr).located rfl) row.fit

#print axioms Incumbent.words
#print axioms header_safe
#print axioms header_exact

end CVPRelease.GroupWinner
