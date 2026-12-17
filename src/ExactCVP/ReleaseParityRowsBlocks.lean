import ExactCVP.ReleaseParityRowsCode

/-! # Exact instruction traces for setup and a single signed cell -/

namespace CVPRelease.ParityRows

open LinftySVP.Algorithm (Memory addressBits bits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives (coinFree)
open Edge (TableAt FitsTable ExactRun)
open Split (IntTable)
open Pilot

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open B.HashRAM (work in_work)

variable {W : Window} {s : Memory} {u n b xp i : ℕ}

/-- The live scratch words at the head of the loop. -/
structure Cursor (i : ℕ) (s : Memory) : Prop where
  left : s 20 = (i : ℤ)
  one : s 21 = 1
  two : s 22 = 2

theorem init_exact (room : 256 < W.hi)
    (wu : u.size ≤ (W.env 0).width) (wn : n.size ≤ (W.env 0).width)
    (ru : s 100 = (u : ℤ)) (rn : s 101 = (n : ℤ)) :
    ∃ z, ExactRun W (block initOps) s z 3 (work 25) ∧ Cursor (u*n) z := by
  have bu : addressBits u ≤ (W.env 0).width := wu
  have bn : addressBits n ≤ (W.env 0).width := wn
  have w1 : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have w2 : bits 2 ≤ (W.env 0).width := address_word (i := 2) (by omega)
  have safe : safeBlock W initOps s := by
    simp [initOps, safeBlock, safeOp, Named.Op.lower, instruction, operands,
      memoryAddresses, ru, rn, bu, bn, w1, w2]
    omega
  have wr : writesIn (work 25) initOps s := by
    simp [initOps, writesIn, Named.Op.lower, writeAddress, in_work]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_, ?_, ?_⟩ <;>
    simp [initOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, ru, rn]

/-- The one-cell trace has a singleton high write set. No read of the
old destination word occurs, including in the width obligations. -/
theorem cell_exact {x : ℤ} (src : 256 < b+i) (dst : 256 < xp+i)
    (hb : b+i < W.hi) (hx : xp+i < W.hi)
    (rb : s 103 = (b : ℤ)) (rx : s 208 = (xp : ℤ)) (cur : Cursor (i+1) s)
    (word : s (b+i) = x) (wide : bits x ≤ (W.env 0).width) :
    ∃ z, ExactRun W (block cellOps) s z 7 (insert (xp+i) (work 25)) ∧
      Cursor i z ∧ z (xp+i) = x % 2 + 1 := by
  have wb : addressBits b ≤ (W.env 0).width := address_word (by omega)
  have wx : addressBits xp ≤ (W.env 0).width := address_word (by omega)
  have wi : addressBits i ≤ (W.env 0).width := address_word (by omega)
  have wc : bits ((i : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have w1 : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have w2 : bits 2 ≤ (W.env 0).width := address_word (i := 2) (by omega)
  have ws : bits ((b : ℤ)+i) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hb.le
  have wd : bits ((xp : ℤ)+i) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hx.le
  have small : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have wm : bits (x%2) ≤ (W.env 0).width := by
    rcases small with h | h <;> rw [h]
    · exact Nat.zero_le _
    · exact w1
  have wt : bits (x%2+1) ≤ (W.env 0).width := by
    rcases small with h | h <;> rw [h]
    · exact w1
    · exact w2
  have nb : b+i ≠ 20 := by omega
  have ns : b+i ≠ 23 := by omega
  have nx : 20 ≠ xp+i := by omega
  have ny : 21 ≠ xp+i := by omega
  have nz : 22 ≠ xp+i := by omega
  have safe : safeBlock W cellOps s := by
    simp [cellOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, cur.left, cur.one, cur.two, rb, rx,
      B.HashRAM.indexNat, nb, ns, word, wb, wx, wi, wc, w1, w2, ws, wd, wm, wt, wide]
    omega
  have wr : writesIn (insert (xp+i) (work 25)) cellOps s := by
    simp [cellOps, writesIn, Named.Op.lower, writeAddress, eval, Finsupp.update_apply,
      cur.left, cur.one, rx, B.HashRAM.indexNat, in_work]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
    simp [cellOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, rb, rx,
      cur.left, cur.one, cur.two, B.HashRAM.indexNat, nb, ns, nx, ny, nz, word]

#print axioms init_exact
#print axioms cell_exact

end CVPRelease.ParityRows
