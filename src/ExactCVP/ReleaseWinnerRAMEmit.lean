import ExactCVP.ReleaseWinnerRAMSelect

namespace CVPRelease.WinnerRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

variable {W : Window} {B : Bases} {u K w k n a : ℕ}
variable {key : Fin u → ℕ} {score : Fin u → ℤ} {i : Fin u}
variable {m v z : Mem}

open Winners (Cell revise scan)
variable {c : Option (Cell u)}

/-! # The last-occurrence test and a single indirect emission -/

def guardWord (i l : Fin u) : ℤ := (i.val : ℤ)+1-((l.val : ℤ)+1)+1

theorem guard_pos {l : Fin u} (le : i.val ≤ l.val) : 0 < guardWord i l ↔ i = l := by
  rw [Fin.ext_iff, guardWord]
  omega

theorem small_int {x : ℤ} (h : x.natAbs ≤ W.hi) : bitCount x ≤ (W.env 0).width :=
  (Nat.size_le_size h).trans (address_word (w := W) (i := W.hi) le_rfl)

theorem guard_bits (hu : u ≤ W.hi) (i l : Fin u) : bitCount (guardWord i l) ≤ (W.env 0).width := by
  apply small_int
  unfold guardWord
  omega

theorem test_run (lay : Layout W B u K) (hk : k < K) (i l : Fin u)
    (base : m 213 = (B.last : ℤ)) (idx : m 20 = (i.val : ℤ)) (one : m 23 = 1)
    (word : m 24 = (k : ℤ)) (last : m (B.last+k) = (l.val : ℤ)+1) :
    Costed W (block testOps) m 5 {26,27} (fun v => v 27 = guardWord i l) := by
  have high := lay.last.high
  have bound := lay.last.bound
  have hu := lay.keys.count
  have ptr : ((B.last : ℤ)+k).toNat = B.last+k := by omega
  have ne : B.last+k ≠ 26 := by omega
  have wp : addrBits B.last ≤ (W.env 0).width := address_word (by omega)
  have wk : addrBits k ≤ (W.env 0).width := address_word (by omega)
  have wi : addrBits i.val ≤ (W.env 0).width := address_word (by omega)
  have wa := addr_add (W := W) (p := B.last) (j := k) (by omega)
  have w1 := one_fit lay.last.room
  have wl : bitCount ((l.val : ℤ)+1) ≤ (W.env 0).width := small_int (by omega)
  have wt : bitCount ((i.val : ℤ)+1) ≤ (W.env 0).width := small_int (by omega)
  have wd : bitCount ((i.val : ℤ)-l.val) ≤ (W.env 0).width := small_int (by omega)
  refine Costed.block _ ?_ ?_ ?_ rfl
  · simp [testOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, memoryAddresses,
      operands, Finsupp.update_apply, base, idx, one, word, ptr, ne, last, wp, wk, wi, wa,
      w1, wl, wt, wd]
    omega
  · simp [testOps, writesIn, Named.Op.lower, opWrite]
  · simp [testOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, base,
      idx, one, word, ptr, ne, last, guardWord]

def emitWrites (B : Bases) (n : ℕ) : Finset ℕ := {25,26,27,220,256,B.out+n}

theorem emit_run (lay : Layout W B u K) (hk : k < K) (space : n < u)
    (win : m 214 = (B.winner : ℤ)) (dest : m 216 = (B.out : ℤ))
    (word : m 24 = (k : ℤ)) (id : m (B.winner+k) = (i.val : ℤ))
    (one : m 23 = 1) (count : m 220 = (n : ℤ)) :
    Costed W (block emitOps) m 6 (emitWrites B n) (fun z =>
      z (B.out+n) = (i.val : ℤ) ∧ z 220 = ((n+1 : ℕ) : ℤ) ∧ z 27 = 0) := by
  have wh := lay.winner.high
  have oh := lay.out.high
  have we := lay.winner.bound
  have oe := lay.out.bound
  have wp : ((B.winner : ℤ)+k).toNat = B.winner+k := by omega
  have op : ((B.out : ℤ)+n).toNat = B.out+n := by omega
  have wn : B.winner+k ≠ 25 := by omega
  have no (a : ℕ) (ha : a ≤ 256) : a ≠ B.out+n := by omega
  have on (a : ℕ) (ha : a ≤ 256) : B.out+n ≠ a := by omega
  have ww : addrBits B.winner ≤ (W.env 0).width := address_word (by omega)
  have wo : addrBits B.out ≤ (W.env 0).width := address_word (by omega)
  have wk : addrBits k ≤ (W.env 0).width := address_word (by omega)
  have wi : addrBits i.val ≤ (W.env 0).width := address_word (by omega)
  have wn' : addrBits n ≤ (W.env 0).width := address_word (by omega)
  have wa := addr_add (W := W) (p := B.winner) (j := k) (by omega)
  have wb := addr_add (W := W) (p := B.out) (j := n) (by omega)
  have w1 := one_fit lay.out.room
  refine Costed.block _ ?_ ?_ ?_ rfl
  · simp [emitOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, memoryAddresses,
      operands, Finsupp.update_apply, win, dest, word, count, one, wp, op, wn, id, no,
      ww, wo, wk, wi, wn', wa, wb, w1, show bitCount (0 : ℤ) = 0 from rfl]
    omega
  · simp [emitOps, writesIn, Named.Op.lower, opWrite, evalOp, Finsupp.update_apply,
      dest, count, op, emitWrites]
  · simp [emitOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, win, dest,
      word, count, one, wp, op, wn, id, no, on]

theorem reset_run (room : 256 < W.hi) (m : Mem) :
    Costed W (block resetOps) m 1 {220} (fun v => v 220 = 0) := by
  refine Costed.block _ ?_ ?_ ?_ rfl
  · simp [resetOps, safeBlock, safeOp, Named.Op.lower, instr, memoryAddresses, operands,
      show bitCount (0 : ℤ) = 0 from rfl]
    omega
  · simp [resetOps, writesIn, Named.Op.lower, opWrite]
  · simp [resetOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply]

#print axioms test_run
#print axioms emit_run
#print axioms reset_run

end CVPRelease.WinnerRAM
