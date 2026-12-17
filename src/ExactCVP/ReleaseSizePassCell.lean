import ExactCVP.ReleaseSizePassLayout

/-! # One scatter iteration, with the actual operands and address trace -/

namespace CVPRelease.SizePass

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table correction change)
open Edge (ExactRun Observed Log TableAt RowAt FitsTable loopLog)
open ScoreRAM (Traced)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, State → MachineState,
  Program → Code, run → execute
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → opEval,
  writeAddress → writeAddr
open Chunks (blockLog indirect)

variable {W : Window} {s y : Mem} {n w a d k : ℕ} {C : Table n}

def rowRegs : Finset ℕ := insert ctl (rg 235 4)

theorem mem_rowRegs {r : ℕ} : r ∈ rowRegs ↔ r = 256 ∨ (235 ≤ r ∧ r < 239) := by
  rw [rowRegs, Finset.mem_insert, mem_rg]
  rfl

theorem delta_eq (i j : Fin n) :
    1 - ((i.val : ℤ)-j.val) / ((i.val : ℤ)-j.val) = delta i j := by
  by_cases e : i = j
  · simp [delta, e]
  have ne : (i.val : ℤ)-j.val ≠ 0 := by
    have := mt Fin.ext e
    omega
  rw [Int.ediv_self ne, delta, ite_eq_right e, sub_self]

theorem delta_exact (i j : Fin n) (l : Layout W a d n)
    (one : s 233 = 1) (cnt : s 235 = ((i.val+1 : ℕ) : ℤ)) (col : s 211 = (j.val : ℤ))
    (wide : BackRAM.width n w n ≤ (W.env 0).width) :
    ∃ y, Traced W (block deltaOps) s y 4 rowRegs [none,none,none,none] ∧
      y 235 = (i.val : ℤ) ∧ y 236 = delta i j := by
  have room := l.room
  have wo : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wc : wordBits ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (i.isLt.trans_le l.bound)
  have wi : LinftySVP.Algorithm.addressBits i.val ≤ (W.env 0).width := address_word (i.isLt.le.trans l.bound)
  have wj : LinftySVP.Algorithm.addressBits j.val ≤ (W.env 0).width := address_word (j.isLt.le.trans l.bound)
  have small (r : Fin n) : wordBits (r.val : ℤ) ≤ n :=
    Nat.size_le.mpr (r.isLt.trans Nat.lt_two_pow_self)
  have wd := (bits_sub_bound _ _ (small i) (small j)).trans ((width_le n w).1.trans wide)
  have wq : wordBits (((i.val : ℤ)-j.val) / ((i.val : ℤ)-j.val)) ≤ (W.env 0).width :=
    (Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)).trans wd
  have safe : safeBlock W deltaOps s := by
    simp [deltaOps, safeBlock, safeOp, Named.Op.lower, instr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, one, cnt, col, wc, wi, wj, wd, wq]
    omega
  have wr : writesIn rowRegs deltaOps s := by
    simp [deltaOps, writesIn, Named.Op.lower, writeAddr, mem_rowRegs]
  refine ⟨_, ⟨ExactRun.ofBlock deltaOps safe wr, rfl,
    Observed.ops _ (by simp [deltaOps, Named.Op.lower]) rfl⟩, ?_, ?_⟩ <;>
    simp [deltaOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, one, cnt,
      col, delta_eq]

def valueLog (d : ℕ) (C : Table n) (i j : Fin n) : Log :=
  [none, some (.read (d+n*n+i.val) (correction C j i)), none]

theorem value_exact (i j : Fin n) (l : Layout W a d n)
    (ptr : s 214 = ((d+n*n : ℕ) : ℤ)) (row : s 235 = (i.val : ℤ))
    (diag : s 236 = delta i j) (cells : RowAt s (d+n*n) (correction C j))
    (fit : FitsTable w C) (wide : BackRAM.width n w n ≤ (W.env 0).width) :
    ∃ y, Traced W (block valueOps) s y 3 {236,237} (valueLog d C i j) ∧
      y 236 = Backsolve.change C i j := by
  have room := l.room
  have hp := l.end
  have ne : d+n*n+i.val ≠ 237 := by have := l.dest; omega
  have lim := (width_le n w).2.trans wide
  have val := (correction_bits fit i j).trans
    ((Nat.mul_le_mul_right (Backsolve.step n w) (Nat.le_succ n)).trans lim)
  have wd := (delta_bits i j).trans ((Nat.le_add_left 1 n).trans ((width_le n w).1.trans wide))
  have wp : LinftySVP.Algorithm.addressBits (d+n*n) ≤ (W.env 0).width := address_word (by omega)
  have wi : LinftySVP.Algorithm.addressBits i.val ≤ (W.env 0).width := address_word (i.isLt.le.trans l.bound)
  have wa : wordBits ((d : ℤ)+n*n+i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
    exact address_word (by omega)
  have eff : ((d : ℤ)+n*n+i.val).toNat = d+n*n+i.val := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, Int.toNat_natCast]
  have wp' : wordBits ((d : ℤ)+n*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact wp
  have safe : safeBlock W valueOps s := by
    simp [valueOps, safeBlock, safeOp, Named.Op.lower, instr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, ptr, row, diag, eff, ne, cells i, wp', wi, wa, wd, val]
    omega
  have wr : writesIn {236,237} valueOps s := by
    simp [valueOps, writesIn, Named.Op.lower, writeAddr]
  refine ⟨_, ⟨ExactRun.ofBlock valueOps safe wr, rfl, ?_⟩, ?_⟩
  · apply Observed.ops _ (by simp [valueOps, Named.Op.lower])
    simp [valueOps, valueLog, blockLog, Named.Op.lower, instr, opEval, indirect,
      Finsupp.update_apply, ptr, row, eff, ne, cells i]
  · simp [valueOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, ptr, row, eff,
      diag, ne, cells i, Backsolve.change, delta]

#print axioms delta_exact
#print axioms value_exact


def storeLog (d : ℕ) (C : Table n) (i j : Fin n) : Log :=
  [none, none, none, some (.write (d+i.val*n+j.val) (Backsolve.change C i j))]

theorem store_exact (i j : Fin n) (l : Layout W a d n)
    (dim : s 230 = (n : ℤ)) (dest : s 232 = (d : ℤ))
    (row : s 235 = (i.val : ℤ)) (col : s 211 = (j.val : ℤ))
    (res : s 236 = Backsolve.change C i j)
    (fit : FitsTable w C) (wide : BackRAM.width n w n ≤ (W.env 0).width) :
    ∃ y, Traced W (block storeOps) s y 4 {238,d+i.val*n+j.val} (storeLog d C i j) ∧
      y (d+i.val*n+j.val) = Backsolve.change C i j ∧ y 235 = (i.val : ℤ) := by
  obtain ⟨lo, _, hi⟩ := l.slot i j
  have room := l.room
  have wv := (change_fit fit i j).trans ((width_le n w).2.trans wide)
  have wn : LinftySVP.Algorithm.addressBits n ≤ (W.env 0).width := address_word l.bound
  have wd : LinftySVP.Algorithm.addressBits d ≤ (W.env 0).width := address_word (by omega)
  have wi : LinftySVP.Algorithm.addressBits i.val ≤ (W.env 0).width :=
    address_word (i.isLt.le.trans l.bound)
  have wj : LinftySVP.Algorithm.addressBits j.val ≤ (W.env 0).width :=
    address_word (j.isLt.le.trans l.bound)
  have wp : wordBits ((i.val : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have wb : wordBits ((d : ℤ)+i.val*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by omega)
  have wa : wordBits ((d : ℤ)+i.val*n+j.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
    exact address_word hi.le
  have eff : ((d : ℤ)+i.val*n+j.val).toNat = d+i.val*n+j.val := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, Int.toNat_natCast]
  have safe : safeBlock W storeOps s := by
    simp [storeOps, safeBlock, safeOp, Named.Op.lower, instr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, dim, dest, row, col, res, eff, wv, wn, wd, wi,
      wj, wp, wb, wa]
    omega
  have wr : writesIn {238,d+i.val*n+j.val} storeOps s := by
    simp [storeOps, writesIn, Named.Op.lower, writeAddr, opEval, Finsupp.update_apply,
      dim, dest, row, col, eff]
  have path := ExactRun.ofBlock storeOps safe wr
  refine ⟨_, ⟨path, rfl, ?_⟩, ?_, (path.frame 235 (by simp; omega)).trans row⟩
  · apply Observed.ops _ (by simp [storeOps, Named.Op.lower])
    simp [storeOps, storeLog, blockLog, Named.Op.lower, instr, opEval, indirect,
      Finsupp.update_apply, dim, dest, row, col, eff, res]
  · simp [storeOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, dim, dest, row,
      col, eff, res]

#print axioms store_exact

end CVPRelease.SizePass
