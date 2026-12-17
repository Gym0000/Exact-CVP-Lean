import ExactCVP.ReleaseGramRAMBatchCode

/-! # Exact pointer arithmetic of the outer countdown -/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun
open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstruction,
  writeAddress → opWriteAddress

variable {W : Window} {s u : Mem} {p q r m n k : ℕ}

structure Cursor (q r m k : ℕ) (s : Mem) : Prop where
  one : s 25 = 1
  count : s 26 = (k : ℤ)
  original : s 212 = ((q+k*m : ℕ) : ℤ)
  residual : s 213 = ((r+k*m : ℕ) : ℤ)

theorem Cursor.keep {a : ℕ} (h : Cursor q r m k s) (high : 257 < a)
    (fr : SameOutside (projectWrites a m) s u) : Cursor q r m k u :=
  ⟨(fr 25 (by rw [mem_projectWrites]; omega)).trans h.one,
    (fr 26 (by rw [mem_projectWrites]; omega)).trans h.count,
    (fr 212 (by rw [mem_projectWrites]; omega)).trans h.original,
    (fr 213 (by rw [mem_projectWrites]; omega)).trans h.residual⟩

theorem seek_exact (lay : BatchLayout W p q r m n) (dim : s 210 = (m : ℤ))
    (orig : s 212 = (q : ℤ)) (res : s 213 = (r : ℤ)) (num : s 216 = (n : ℤ)) :
    ∃ u, ExactRun W (block seekOps) s u 5 cursorWrites ∧ Cursor q r m n u := by
  have room := lay.room
  have qe := lay.qEnd
  have re := lay.rEnd
  have wm : addrBits m ≤ (W.env 0).width := address_word lay.dim
  have wn : addrBits n ≤ (W.env 0).width := address_word lay.count
  have wq : addrBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have wr : addrBits r ≤ (W.env 0).width := address_word (i := r) (by omega)
  have one : ramBits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have prod : ramBits ((n : ℤ)*m) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have safe : safeBlock W seekOps s := by
    simp [seekOps, safeBlock, safeOp, Named.Op.lower, opInstruction, opEval, operands,
      memoryAddresses, Finsupp.update_apply, dim, orig, res, num, wm, wn, wq, wr, one, prod]
    omega
  have writes : writesIn cursorWrites seekOps s := by
    simp [seekOps, writesIn, Named.Op.lower, opWriteAddress, mem_cursorWrites]
  refine ⟨_, ExactRun.ofBlock seekOps safe writes, ?_⟩
  constructor <;> simp [seekOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
    dim, orig, res, num]

theorem back_exact (lay : BatchLayout W p q r m n) (dim : s 210 = (m : ℤ))
    (cur : Cursor q r m (k+1) s) (hk : k < n) :
    ∃ u, ExactRun W (block backOps) s u 3 cursorWrites ∧ Cursor q r m k u := by
  have room := lay.room
  have wm : addrBits m ≤ (W.env 0).width := address_word lay.dim
  have one : ramBits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wc : ramBits ((k : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (hk.trans_le lay.count)
  have addr (a : ℕ) (ha : a+n*m ≤ W.hi) :
      ramBits ((a : ℤ)+((k : ℤ)+1)*m) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ, ← Nat.cast_mul, ← Nat.cast_add]
    exact address_word ((Nat.add_le_add_left (Nat.mul_le_mul_right m hk) a).trans ha)
  have safe : safeBlock W backOps s := by
    simp [backOps, safeBlock, safeOp, Named.Op.lower, opInstruction, opEval, operands,
      memoryAddresses, Finsupp.update_apply, dim, cur.one, cur.count, cur.original, cur.residual,
      wm, one, wc, addr q lay.qEnd, addr r lay.rEnd]
    omega
  have writes : writesIn cursorWrites backOps s := by
    simp [backOps, writesIn, Named.Op.lower, opWriteAddress, mem_cursorWrites]
  refine ⟨_, ExactRun.ofBlock backOps safe writes, ?_⟩
  constructor <;> simp [backOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
    dim, cur.one, cur.count, cur.original, cur.residual] <;> ring

#print axioms back_exact

end CVPRelease.GramRAM
