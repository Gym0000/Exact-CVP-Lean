import ExactCVP.ReleaseMatVecLayout

/-! # Installation, row selection and the single output store -/

namespace CVPRelease.MatVec

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge
open scoped Matrix

open Chunks (Access indirect blockLog)

variable {W : Window} {s u : Memory} {p q r m n w : ℕ} {a : ℤ}
  {D : Mat m n} {x : Vec n} {b ok : Bool}

def factor (b : Bool) (a : ℤ) : ℤ := if b then a else 1

theorem factor_bits (b : Bool) (ha : bits a ≤ w) : bits (factor b a) ≤ w+1 := by
  cases b
  · change bits (1 : ℤ) ≤ w+1
    rw [show bits (1 : ℤ) = 1 by decide]
    omega
  · exact ha.trans (Nat.le_succ _)

/-- All five working registers are assigned before use. Rejection changes
the stride and the entire scalar loop bound together. -/
theorem start_exact (lay : Layout W p q r m n) (args : Args p q r m n a ok s)
    (b : Bool) (ha : bits (factor b a) ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block (startOps b)) s u 5 scratch ∧ Outer u m ∧
      u 202 = ((if ok then n else 0 : ℕ) : ℤ) ∧ u 28 = (q : ℤ) ∧ u 200 = factor b a := by
  have room := lay.room
  have hm : addressBits m ≤ (W.env 0).width := address_word lay.rows
  have hn : addressBits n ≤ (W.env 0).width := address_word lay.cols
  have hq : addressBits q ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.vectorEnd)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have bit : bits (if ok then 1 else 0) ≤ (W.env 0).width := by
    cases ok
    · exact Nat.zero_le _
    · exact one
  have safe : safeBlock W (startOps b) s := by
    cases b <;> simp [startOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, args.rows, args.cols, args.flag,
      args.vector, args.factor, hm, hn, hq, one, bit, factor] at ha ⊢ <;> omega
  have wr : writesIn scratch (startOps b) s := by
    cases b <;> simp [startOps, writesIn, Named.Op.lower, Op.writeAddress, mem_scratch]
  refine ⟨_, ExactRun.ofBlock (startOps b) safe wr, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    cases b <;> simp [startOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      args.rows, args.cols, args.vector, args.factor, args.flag, factor]

theorem select_exact (i : Fin m) (lay : Layout W p q r m n) (h : Ready p q r a D x s)
    (live : Outer s (i.val+1)) :
    ∃ u, ExactRun W (block selectOps) s u 3 rowScratch ∧ Outer u i.val ∧
      u 27 = ((p+i.val*n : ℕ) : ℤ) := by
  have room := lay.room
  have hp := (lay.row i).pEnd
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word lay.cols
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (i.isLt.le.trans lay.rows)
  have wc : bits ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (i.isLt.trans_le lay.rows)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have offset : bits ((i.val : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have safe : safeBlock W selectOps s := by
    simp [selectOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, live.count, live.one, h.matrix, h.cols,
      wp, wn, wi, wc, one, offset]
    omega
  have wr : writesIn rowScratch selectOps s := by
    simp [selectOps, writesIn, Named.Op.lower, Op.writeAddress, rowScratch, mem_controlWrites]
  refine ⟨_, ExactRun.ofBlock selectOps safe wr, ⟨?_, ?_⟩, ?_⟩ <;>
    simp [selectOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      live.one, live.count, h.cols, h.matrix]

/-- The scale and store use the actual accumulator returned by the inner loop. -/
theorem emit_exact {z : ℤ} (i : Fin m) (lay : Layout W p q r m n)
    (dest : s 214 = (r : ℤ)) (count : s 26 = (i.val : ℤ))
    (fac : s 200 = a) (acc : s 22 = z)
    (wa : bits a ≤ (W.env 0).width) (wz : bits z ≤ (W.env 0).width)
    (prod : bits (a*z) ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block emitOps) s u 3 {22, 29, r+i.val} ∧ u (r+i.val) = a*z ∧
      Observed (block emitOps) s [none, none, some (.write (r+i.val) (a*z))] := by
  obtain ⟨lo, hi⟩ := lay.slot i
  have wr : addressBits r ≤ (W.env 0).width := address_word (i := r) (by omega)
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (i := i.val) (by omega)
  have addr : bits ((r : ℤ) + i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hi.le
  have eff : ((r : ℤ) + i.val).toNat = r + i.val := by omega
  have safe : safeBlock W emitOps s := by
    simp [emitOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, dest, count, fac, acc, wa, wz, prod, wr, wi, addr, eff]
    omega
  have writesHere : writesIn {22, 29, r+i.val} emitOps s := by
    simp [emitOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval, Finsupp.update_apply,
      dest, count, eff]
  refine ⟨_, ExactRun.ofBlock emitOps safe writesHere, ?_, ?_⟩
  · simp [emitOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      dest, count, fac, acc, eff]
  · apply Observed.ops _ (by simp [emitOps, Named.Op.lower])
    simp [emitOps, blockLog, Named.Op.lower, Op.instruction, Op.eval, indirect,
      Finsupp.update_apply, dest, count, fac, acc, eff]

#print axioms start_exact
#print axioms select_exact
#print axioms emit_exact

end CVPRelease.MatVec
