import ExactCVP.ReleaseSparsePairsLayout

/-! # Decoding a flat index and computing the three absolute read addresses -/

namespace CVPRelease.SparsePairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)
open ScoreRAM (Traced)

variable {W : Window} {s a b : LinftySVP.Algorithm.Memory} {D : Bases} {u v m n w : ℕ}
  {X : IntTable u n} {Y : IntTable v n} {h : Coeff n}

variable {c d : ℕ}

/-- Each division certificate includes positivity and the width of the
multiply-back used to recover the remainder. -/
theorem decode (k : Fin (c*d)) (bound : c*d ≤ W.hi) :
    0 < d ∧ (k.val : ℤ) / d = (k.divNat.val : ℤ) ∧
    (k.val : ℤ) - (k.val : ℤ) / d * d = (k.modNat.val : ℤ) ∧
    LinftySVP.Algorithm.addressBits k.val ≤ (W.env 0).width ∧
    LinftySVP.Algorithm.addressBits d ≤ (W.env 0).width ∧
    LinftySVP.Algorithm.bits ((k.val : ℤ) / d) ≤ (W.env 0).width ∧
    LinftySVP.Algorithm.bits ((k.val : ℤ) / d * d) ≤ (W.env 0).width := by
  have hd := Nat.zero_lt_of_lt k.modNat.isLt
  have hc := Nat.zero_lt_of_lt k.divNat.isLt
  have div : (k.val : ℤ) / d = (k.divNat.val : ℤ) := (Int.natCast_ediv ..).symm
  have flatEq := Edge.flat_index k
  refine ⟨hd, div, ?_, address_word (k.isLt.le.trans bound),
    address_word ((Nat.le_mul_of_pos_left d hc).trans bound), ?_, ?_⟩
  · rw [div, sub_eq_iff_eq_add']
    exact_mod_cast flatEq.symm
  · rw [div]
    exact address_word (k.divNat.isLt.le.trans ((Nat.le_mul_of_pos_right _ hd).trans bound))
  · rw [div, ← Nat.cast_mul]
    exact address_word (by omega)

theorem column_exact (room : 256 < W.hi) (bound : c*n ≤ W.hi)
    (k : Fin (c*n)) (idx : s 52 = (k.val : ℤ)) (stride : s 211 = (n : ℤ)) :
    ∃ a, Traced W (block columnOps) s a 3 temps [none,none,none] ∧
      a 43 = (k.divNat.val : ℤ) ∧ a 44 = (k.modNat.val : ℤ) := by
  obtain ⟨_, _, sub, wk, wn, wi, wp⟩ := decode k bound
  have safe : safeBlock W columnOps s := by
    simp [columnOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, operands, memoryAddresses, Finsupp.update_apply,
      idx, stride, wk, wn, wi, wp]
    omega
  have writes : writesIn temps columnOps s := by
    simp [columnOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, mem_temps]
  refine ⟨_, ⟨ExactRun.ofBlock columnOps safe writes, rfl,
    Observed.ops _ (by simp [columnOps, Named.Op.lower]) rfl⟩, ?_, ?_⟩ <;>
    simp [columnOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, idx, stride]
  simpa using sub

theorem index_exact (room : 256 < W.hi) (bound : u*v ≤ W.hi)
    (i : Fin (u*v)) (idx : s 43 = (i.val : ℤ)) (count : s 201 = (v : ℤ)) :
    ∃ a, Traced W (block indexOps) s a 3 (rg 45 2) [none,none,none] ∧
      a 45 = (i.divNat.val : ℤ) ∧ a 46 = (i.modNat.val : ℤ) := by
  obtain ⟨_, _, sub, wk, wn, wi, wp⟩ := decode i bound
  have safe : safeBlock W indexOps s := by
    simp [indexOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, operands, memoryAddresses, Finsupp.update_apply,
      idx, count, wk, wn, wi, wp]
    omega
  have writes : writesIn (rg 45 2) indexOps s := by
    simp [indexOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, mem_rg]
  refine ⟨_, ⟨ExactRun.ofBlock indexOps safe writes, rfl,
    Observed.ops _ (by simp [indexOps, Named.Op.lower]) rfl⟩, ?_, ?_⟩ <;>
    simp [indexOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, idx, count]
  simpa using sub

theorem Region.offset {p : ℕ} (r : Region W p (c*n)) (i : Fin c) (hn : 0 < n) :
    LinftySVP.Algorithm.addressBits p ≤ (W.env 0).width ∧
    LinftySVP.Algorithm.addressBits i.val ≤ (W.env 0).width ∧
    LinftySVP.Algorithm.bits ((i.val : ℤ)*n) ≤ (W.env 0).width ∧
    LinftySVP.Algorithm.bits ((p : ℤ)+i.val*n) ≤ (W.env 0).width := by
  have last := (r.row i).finish
  have hi := Nat.le_mul_of_pos_right i.val hn
  refine ⟨address_word (by omega), address_word (by omega), ?_, ?_⟩
  · rw [← Nat.cast_mul]
    exact address_word (by omega)
  · rw [← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by omega)

theorem addresses_exact (lay : PairLayout W D u v n) (args : PairArgs D u v n s)
    (i : Fin u) (j : Fin v) (l : Fin n) (x : s 45 = (i.val : ℤ)) (y : s 46 = (j.val : ℤ))
    (col : s 44 = (l.val : ℤ)) :
    ∃ a, Traced W (block addressOps) s a 7 temps (List.replicate 7 none) ∧
      a 45 = ((D.x+i.val*n+l.val : ℕ) : ℤ) ∧ a 46 = ((D.y+j.val*n+l.val : ℕ) : ℤ) ∧
      a 47 = ((D.shift+l.val : ℕ) : ℤ) := by
  have room := lay.sums.room
  have hn := Nat.zero_lt_of_lt l.isLt
  obtain ⟨wx, wi, wxo, wxr⟩ := lay.left.offset i hn
  obtain ⟨wy, wj, wyo, wyr⟩ := lay.right.offset j hn
  have wh : LinftySVP.Algorithm.addressBits D.shift ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.shift.finish)
  have wn : LinftySVP.Algorithm.addressBits n ≤ (W.env 0).width := address_word lay.shift.size
  have wl : LinftySVP.Algorithm.addressBits l.val ≤ (W.env 0).width :=
    address_word (l.isLt.le.trans lay.shift.size)
  have safe : safeBlock W addressOps s := by
    simp [addressOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, operands, memoryAddresses, Finsupp.update_apply,
      args.left, args.right, args.stride, args.shift, x, y, col, wx, wi, wxo, wxr, wy, wj, wyo,
      wyr, wh, wn, wl]
    omega
  have writes : writesIn temps addressOps s := by
    simp [addressOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress,
      mem_temps]
  refine ⟨_, ⟨ExactRun.ofBlock addressOps safe writes, rfl,
    Observed.ops _ (by simp [addressOps, Named.Op.lower]) rfl⟩, ?_, ?_, ?_⟩ <;>
    simp [addressOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, args.left, args.right, args.stride, args.shift, x, y, col]

#print axioms decode
#print axioms addresses_exact

end CVPRelease.SparsePairs
