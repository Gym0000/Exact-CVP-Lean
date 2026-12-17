import ExactCVP.ReleaseQueryRAMDot

/-! # Writing dimensions and initializing the rectangular loop -/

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

/-- Resident dimensions and loop-invariant registers. -/
structure Header (r m n : ℕ) (s : Memory) : Prop where
  rows : s r = (m : ℤ)
  cols : s (r+1) = (n : ℤ)
  one : s 236 = 1
  base : s 238 = ((r+2 : ℕ) : ℤ)

theorem header_exact (lay : Layout W p q r m n) (args : Args p q r m n e s)
    (hw : width m n w ≤ W.width) :
    ∃ u, ExactRun W (block headerOps) s u 6 (writes r m n) ∧
      Header r m n u ∧ u 237 = ((m*n : ℕ) : ℤ) := by
  have lo := lay.destHigh
  have hi := lay.destEnd
  unfold count at hi
  have room := lay.room
  have wr : addressBits r ≤ (W.env 0).width := address_word (i := r) (by omega)
  have wm : addressBits m ≤ (W.env 0).width := by
    apply le_trans _ (wide hw)
    change m.size ≤ _
    unfold width
    omega
  have wn : addressBits n ≤ (W.env 0).width := address_word lay.cols
  have unit : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wp : bits ((r : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have dest : ((r : ℤ)+1).toNat = r+1 := by omega
  have n231 : 231 ≠ r := by omega
  have n236 : 236 ≠ r := by omega
  have n238 : 238 ≠ r := by omega
  have k236 : 236 ≠ r+1 := by omega
  have k238 : 238 ≠ r+1 := by omega
  have safe : safeBlock W headerOps s := by
    simp [headerOps, safeBlock, safeOp, lower, instruction, eval, operands, memoryAddresses,
      Finsupp.update_apply, args.rows, args.cols, args.dest, dest, n231, n236, n238, k236, k238,
      wr, wm, wn, wp]
    omega
  have written : writesIn (writes r m n) headerOps s := by
    simp [headerOps, writesIn, lower, writeAddress, eval, Finsupp.update_apply, args.dest,
      n238, dest, mem_writes, count]
    omega
  have n237 : 237 ≠ r := by omega
  have k237 : 237 ≠ r+1 := by omega
  have r238 : r ≠ 238 := Ne.symm n238
  have t238 : r+1 ≠ 238 := Ne.symm k238
  refine ⟨_, ExactRun.ofBlock headerOps safe written, ⟨?_,?_,?_,?_⟩, ?_⟩ <;>
    simp [headerOps, evalBlock, lower, eval, Finsupp.update_apply, args.rows, args.cols,
      args.dest, dest, n231, n236, n237, n238, k236, k237, k238, r238, t238]
  omega

#print axioms header_exact

end CVPRelease.QueryRAM
