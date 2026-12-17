import ExactCVP.ReleaseDistinctRowsCopy

/-! # Physical ID lookup, stride multiplication and row pointers -/

namespace CVPRelease.DistinctRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured.Op renaming instruction → opInstruction, eval → evalOp, writeAddress → opWrite
open Edge (ExactRun)
open StableLast (Area)

variable {W : Window} {m : Mem} {n k p src ids dst t : ℕ}

theorem init_exact (a : Area W ids k) (count : m 22 = (k : ℤ)) :
    ∃ v, ExactRun W (block initOps) m v 2 gatherRegs ∧ v 23 = 1 ∧ v 20 = (k : ℤ) := by
  have room := a.room
  have one : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wk : addrBits k ≤ (W.env 0).width := address_word a.count
  have safe : safeBlock W initOps m := by
    simp [initOps, safeBlock, safeOp, Named.Op.lower, opInstruction, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, count, wk, one]
    omega
  have writes : writesIn gatherRegs initOps m := by
    simp [initOps, writesIn, Named.Op.lower, opWrite, mem_gatherRegs]
  refine ⟨_, ExactRun.ofBlock initOps safe writes, ?_, ?_⟩ <;>
    simp [initOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, count]

/-- Look up the ID of the next unfilled rank, including ID zero. -/
theorem pick_exact (a : Area W ids k) (args : GatherArgs m src ids dst k p)
    (j : Fin k) (i : Fin n) (hn : n ≤ W.hi) (rank : j.val + (t+1) = k)
    (rem : m 20 = ((t+1 : ℕ) : ℤ)) (one : m 23 = 1) (read : m (ids+j.val) = (i.val : ℤ)) :
    ∃ v, ExactRun W (block pickOps) m v 4 {20, 21, 24} ∧
      v 20 = (t : ℤ) ∧ v 21 = (j.val : ℤ) ∧ v 24 = (i.val : ℤ) := by
  have high := a.high
  have hi := a.bound
  have sub : (k : ℤ) - ((t : ℤ)+1) = j.val := by omega
  have addr : ((ids : ℤ)+j.val).toNat = ids+j.val := by omega
  have ne (r : ℕ) (hr : r ≤ 256) : ids+j.val ≠ r := by omega
  have wo : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wk : addrBits k ≤ (W.env 0).width := address_word a.count
  have wi : addrBits i.val ≤ (W.env 0).width := address_word (by omega)
  have wj : addrBits j.val ≤ (W.env 0).width := address_word (by omega)
  have wb : addrBits ids ≤ (W.env 0).width := address_word (by omega)
  have wt : bitCount ((t : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have wa : bitCount ((ids : ℤ)+j.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have safe : safeBlock W pickOps m := by
    simp [pickOps, safeBlock, safeOp, Named.Op.lower, opInstruction, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, args.stream, args.count, rem, one, sub, addr,
      ne, read, wk, wi, wj, wb, wt, wa, wo]
    omega
  have writes : writesIn {20, 21, 24} pickOps m := by
    simp [pickOps, writesIn, Named.Op.lower, opWrite]
  refine ⟨_, ExactRun.ofBlock pickOps safe writes, ?_, ?_, ?_⟩ <;>
    simp [pickOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, args.stream,
      args.count, rem, one, sub, addr, ne, read]

theorem GatherLayout.rows (lay : GatherLayout W src ids dst n k p) (i : Fin n) (j : Fin k) :
    Edge.RowLayout W (src+i.val*p) (dst+j.val*p) p := by
  have hi := lay.source.high
  have hj := lay.dest.high
  have ea := lay.source.bound
  have eb := lay.dest.bound
  have := Edge.row_end i p
  have := Edge.row_end j p
  constructor <;> omega

theorem point_exact (lay : GatherLayout W src ids dst n k p) (args : GatherArgs m src ids dst k p)
    (i : Fin n) (j : Fin k) (hn : n ≤ W.hi)
    (one : m 23 = 1) (idWord : m 24 = (i.val : ℤ)) (rank : m 21 = (j.val : ℤ)) :
    ∃ v, ExactRun W (block pointOps) m v 5 rowRegs ∧
      Cursor v (src+i.val*p) (dst+j.val*p) p := by
  have rows := lay.rows i j
  have room := rows.room
  have a := rows.pEnd
  have b := rows.qEnd
  have wo : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wi : addrBits i.val ≤ (W.env 0).width := address_word (by omega)
  have wj : addrBits j.val ≤ (W.env 0).width := address_word (j.isLt.le.trans lay.stream.count)
  have wp : addrBits p ≤ (W.env 0).width := address_word (by omega)
  have ws : addrBits src ≤ (W.env 0).width := address_word (by omega)
  have wd : addrBits dst ≤ (W.env 0).width := address_word (by omega)
  have wa : bitCount ((i.val : ℤ)*p) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have wb : bitCount ((j.val : ℤ)*p) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have safe : safeBlock W pointOps m := by
    simp [pointOps, safeBlock, safeOp, Named.Op.lower, opInstruction, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, args.source, args.stride, args.dest, idWord,
      rank, one, wi, wj, wp, ws, wd, wa, wb, wo]
    omega
  have writes : writesIn rowRegs pointOps m := by
    simp [pointOps, writesIn, Named.Op.lower, opWrite, mem_rowRegs]
  refine ⟨_, ExactRun.ofBlock pointOps safe writes, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp [pointOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply,
      args.source, args.stride, args.dest, idWord, rank, one]

#print axioms pick_exact
#print axioms point_exact

end CVPRelease.DistinctRows
