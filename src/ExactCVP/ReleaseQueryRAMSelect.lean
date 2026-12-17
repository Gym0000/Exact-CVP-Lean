import ExactCVP.ReleaseQueryRAMHeader

/-! # Selecting a matrix row and an untransposed right column -/

namespace CVPRelease.QueryRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun FitsTable TableAt)
open MatVec (Mat Vec)
open Spec (Basis)
open scoped Matrix
open LinftySVP.Algorithm.Structured.Named.Op (lower)

variable {W : Window} {s u : Memory} {m n p q r w k : ℕ} {e : ℤ}
  {X : Mat m n} {D : Mat n n} {A : Basis m n}

/-- We subtract the remainder from the flat offset to get the row offset.
A valid entry already implies n is positive. -/
theorem select_aux (i : Fin (m*n)) (j t : ℕ) (npos : j < n)
    (offset : t*n+j = i.val) (rem : (i.val : ℤ) % n = (j : ℤ)) (lay : Layout W p q r m n)
    (args : Args p q r m n e s) (one : s 236 = 1) (cnt : s 237 = ((i.val+1 : ℕ) : ℤ)) :
    ∃ u, ExactRun W (block selectOps) s u 8 (insert 237 temps) ∧
      u 237 = (i.val : ℤ) ∧ u 27 = ((p+t*n : ℕ) : ℤ) ∧
      u 28 = ((q+j : ℕ) : ℤ) ∧ Edge.Live u n 0 := by
  have room := lay.room
  have hp := lay.leftEnd
  have hq := lay.rightEnd
  have total := lay.total
  have unit : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word lay.cols
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wq : addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (i := i.val) (by omega)
  have wc : bits ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have diff : (i.val : ℤ) - (j : ℤ) = t * (n : ℤ) := by
    rw [← Nat.cast_mul]
    omega
  have off : bits ((t : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have col : addressBits j ≤ (W.env 0).width :=
    address_word (npos.le.trans lay.cols)
  have safe : safeBlock W selectOps s := by
    simp [selectOps, safeBlock, safeOp, lower, instruction, eval, operands, memoryAddresses,
      Finsupp.update_apply, one, cnt, args.left, args.right, args.cols, rem, diff,
      wi, wc, wp, wq, wn, col, off]
    omega
  have wr : writesIn (insert 237 temps) selectOps s := by
    simp [selectOps, writesIn, lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock selectOps safe wr, ?_, ?_, ?_, ⟨?_,?_,?_⟩⟩ <;>
    simp [selectOps, evalBlock, lower, eval, Finsupp.update_apply, one, cnt, args.left,
      args.right, args.cols, rem, diff]

theorem Input.sources (h : Input p q r e X D s) (i : Fin m) (j : Fin n)
    (l : s 27 = ((p+i.val*n : ℕ) : ℤ)) (d : s 28 = ((q+j.val : ℕ) : ℤ)) :
    Sources (p+i.val*n) (q+j.val) (X i) (fun k => D k j) s := by
  refine ⟨l, d, h.args.cols, h.left i, fun a => ?_⟩
  rw [show q+j.val+a.val*n = q+a.val*n+j.val by omega]
  exact h.right a j

#print axioms select_aux

end CVPRelease.QueryRAM
