import ExactCVP.ReleaseTrimRAMRows

/-! Each positive iteration decodes the next flat offset and loads the
corresponding ID. The one-past-end pointers are allowed for empty regions. -/
namespace CVPRelease.TrimRAM
open LinftySVP.Algorithm.Structured (SameOutside Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm (Memory bits addressBits Program State run bits_add_bound bits_mul_bound bits_sub_bound)

variable {W : Window} {s y : Memory} {c : Params} {u w k : ℕ} {f : Fin u → ℤ}
variable {src dst n : ℕ} {Z : IntTable u n} {is : List (Fin u)}

theorem TableLayout.stride_word (l : TableLayout W c src dst u n w) :
    addressBits n ≤ (W.env 0).width := data_word (z := (n : ℤ)) l.stride

theorem CopyInput.end_le (h : CopyInput c src dst Z is s) (l : TableLayout W c src dst u n w) :
    dst + is.length*n ≤ W.hi :=
  (Nat.add_le_add_left (Nat.mul_le_mul_right n h.le) dst).trans l.dstEnd

theorem init_copy_exact (l : TableLayout W c src dst u n w) (h : CopyInput c src dst Z is s) :
    ∃ y, ExactRun W (block copyInit) s y 2 copyRegs ∧ Copying c src dst Z is (is.length*n) y := by
  have hi := l.room
  have wc : addressBits is.length ≤ (W.env 0).width := address_word (h.le.trans l.count)
  have wn := l.stride_word
  have wm : bits ((is.length : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word ((Nat.le_add_left ..).trans (h.end_le l))
  have safe : safeBlock W copyInit s := by
    simp [copyInit, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, h.count, h.rows.stride, h.one, wc, wn, wm, l.one]
    omega
  have writes : writesIn copyRegs copyInit s := by
    simp [copyInit, writesIn, lower, Op.writeAddress, mem_copyRegs]
  have path := ExactRun.ofBlock _ safe writes
  refine ⟨_, path, h.keep l (path.frame.mono Finset.subset_union_left), ?_, ?_, ?_⟩
  · simp [copyInit, evalBlock, lower, Op.eval, Finsupp.update_apply, h.count, h.rows.stride]
  · simp [copyInit, evalBlock, lower, Op.eval, Finsupp.update_apply, h.count, h.rows.stride, h.one]
  · simp

theorem decode_math {v : ℕ} (i : Fin (v*n)) :
    0 < n ∧ (i.val : ℤ) / n = (i.divNat.val : ℤ) ∧
    (i.val : ℤ) - (i.divNat.val : ℤ)*n = (i.modNat.val : ℤ) := by
  refine ⟨Nat.zero_lt_of_lt i.modNat.isLt, (Int.natCast_ediv ..).symm, ?_⟩
  rw [sub_eq_iff_eq_add']
  exact_mod_cast (Edge.flat_index i).symm

structure Decoded (c : Params) (src dst : ℕ) (Z : IntTable u n) (is : List (Fin u))
    (k : ℕ) (i : Fin (is.length*n)) (s : Memory) : Prop where
  cursor : Copying c src dst Z is k s
  offset : s 52 = (i.val : ℤ)
  id : s 53 = ((is.get i.divNat).val : ℤ)
  col : s 54 = (i.modNat.val : ℤ)

theorem decode_exact (l : TableLayout W c src dst u n w) (h : Copying c src dst Z is (k+1) s)
    (i : Fin (is.length*n)) (idx : i.val + (k+1) = is.length*n) :
    ∃ y, ExactRun W (block decodeOps) s y 6 copyRegs ∧ Decoded c src dst Z is (k+1) i y := by
  have hi := l.idsEnd
  have lo := l.idsHigh
  have le := h.input.le
  have last := h.input.end_le l
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (by omega)
  have wp : addressBits c.ids ≤ (W.env 0).width := address_word (by omega)
  have wm : bits (s 50) ≤ (W.env 0).width := by
    rw [h.size]
    exact address_word (by omega)
  have wk : bits (s 51) ≤ (W.env 0).width := by rw [h.rem]; exact address_word (by omega)
  have offset : s 50 - s 51 = (i.val : ℤ) := by rw [h.size, h.rem]; omega
  obtain ⟨pos, div, sub⟩ := decode_math i
  have wr : addressBits i.divNat.val ≤ (W.env 0).width := address_word (by omega)
  have wmul : bits ((i.divNat.val : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by have := Edge.flat_index i; omega)
  have wa : bits ((c.ids : ℤ)+i.divNat.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have eff : ((c.ids : ℤ)+i.divNat.val).toNat = c.ids+i.divNat.val := by omega
  have ne52 : c.ids+i.divNat.val ≠ 52 := by omega
  have ne53 : c.ids+i.divNat.val ≠ 53 := by omega
  have ne54 : c.ids+i.divNat.val ≠ 54 := by omega
  have got : s (c.ids+i.divNat.val) = ((is.get i.divNat).val : ℤ) := h.input.ids _ i.divNat.isLt
  have word : addressBits (is.get i.divNat).val ≤ (W.env 0).width := address_word (by omega)
  simp only [List.get_eq_getElem] at got word
  change c.ids+i.val/n ≠ 52 at ne52
  change c.ids+i.val/n ≠ 53 at ne53
  change c.ids+i.val/n ≠ 54 at ne54
  change s (c.ids+i.val/n) = ((is[i.val/n]'i.divNat.isLt).val : ℤ) at got
  change addressBits (is[i.val/n]'i.divNat.isLt).val ≤ _ at word
  rw [← div] at sub wmul wa eff
  have wdiv : bits ((i.val : ℤ) / n) ≤ (W.env 0).width := by rw [div]; exact wr
  have safe : safeBlock W decodeOps s := by
    simp [decodeOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, offset, h.input.rows.stride, h.input.base,
      eff, ne52, ne53, ne54, got, wm, wk, wi, wp, wdiv, wmul, wa, l.stride_word, word]
    omega
  have writes : writesIn copyRegs decodeOps s := by
    simp [decodeOps, writesIn, lower, Op.writeAddress, mem_copyRegs]
  have path := ExactRun.ofBlock _ safe writes
  have cur : Copying c src dst Z is (k+1) (evalBlock decodeOps s) := by
    have := l.dstHigh
    refine ⟨h.input.keep l (path.frame.mono Finset.subset_union_left), ?_, ?_,
      fun j lt => (path.frame (dst+j.val) (by rw [mem_copyRegs]; omega)).trans (h.written j lt)⟩ <;>
      simp [decodeOps, evalBlock, lower, Op.eval, Finsupp.update_apply, h.size, h.rem]
  refine ⟨_, path, cur, ?_, ?_, ?_⟩ <;>
    simp [decodeOps, evalBlock, lower, Op.eval, Finsupp.update_apply, offset, h.input.rows.stride,
      h.input.base, eff, ne52, ne53, ne54, got, sub]
  rfl

#print axioms decode_exact
end CVPRelease.TrimRAM
