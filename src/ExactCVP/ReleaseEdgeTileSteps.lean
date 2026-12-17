import ExactCVP.ReleaseEdgeLayout

/-!
# Straight-line blocks of the matrix caller

The outer index counts down in output words. Division is reached only with
an index in `Fin (T*T)`. Every row offset and the product used to recover
the remainder fit the address budget.
-/

namespace CVPRelease.Edge

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {W : Window} {m u : Memory} {p q out T d : ℕ}

/-- Only two outer temporaries must survive the scalar call. -/
structure Outer (m : Memory) (k : ℕ) : Prop where
  one : m 25 = 1
  count : m 26 = (k : ℤ)

theorem Outer.keep {k : ℕ} (h : Outer m k) (fr : SameOutside edgeWrites m u) : Outer u k :=
  ⟨(fr 25 (by rw [mem_edgeWrites]; omega)).trans h.one,
   (fr 26 (by rw [mem_edgeWrites]; omega)).trans h.count⟩

/-- The square is formed by the machine, including when the side is zero. -/
theorem tileInit_exact (lay : TileLayout W p q out T d) (side : m 203 = (T : ℤ)) :
    ∃ u, ExactRun W (block tileInit) m u 2 controlWrites ∧ Outer u (T*T) := by
  have room := lay.room
  have wt : addressBits T ≤ (W.env 0).width := address_word lay.side_bound
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W tileInit m := by
    simp [tileInit, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, side, wt, one]
    omega
  have writes : writesIn controlWrites tileInit m := by
    simp [tileInit, writesIn, Named.Op.lower, Op.writeAddress, mem_controlWrites]
  refine ⟨_, ExactRun.ofBlock tileInit safe writes, ?_⟩
  constructor <;> simp [tileInit, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, side]

theorem pair_arithmetic (k : Fin (T*T)) :
    0 < T ∧ (k.val : ℤ) / (T : ℤ) = (k.divNat.val : ℤ) ∧
      (k.val : ℤ) - (k.divNat.val : ℤ) * T = (k.modNat.val : ℤ) := by
  refine ⟨Nat.zero_lt_of_lt k.divNat.isLt, (Int.natCast_ediv ..).symm, ?_⟩
  rw [sub_eq_iff_eq_add']
  exact_mod_cast (flat_index k).symm

theorem pair_exact (k : Fin (T*T)) (lay : TileLayout W p q out T d)
    (side : m 203 = (T : ℤ)) (live : Outer m (k.val+1)) :
    ∃ u, ExactRun W (block pairOps) m u 4 controlWrites ∧ Outer u k.val ∧
      u 27 = (k.divNat.val : ℤ) ∧ u 28 = (k.modNat.val : ℤ) := by
  have room := lay.room
  have hk := k.isLt.trans_le lay.count_bound
  obtain ⟨_, div, sub⟩ := pair_arithmetic k
  have wt : addressBits T ≤ (W.env 0).width := address_word lay.side_bound
  have wk : addressBits k.val ≤ (W.env 0).width := address_word hk.le
  have wc : bits ((k.val : ℤ) + 1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word hk
  have wi : bits ((k.val : ℤ) / T) ≤ (W.env 0).width := by
    rw [div]
    exact address_word (k.divNat.isLt.le.trans lay.side_bound)
  have wp : bits ((k.val : ℤ) / T * T) ≤ (W.env 0).width := by
    rw [div]
    rw [← Nat.cast_mul]
    have := flat_index k
    exact address_word (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W pairOps m := by
    simp [pairOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, side, live.one, live.count,
      wt, wk, wc, wi, wp, one]
    omega
  have writes : writesIn controlWrites pairOps m := by
    simp [pairOps, writesIn, Named.Op.lower, Op.writeAddress, mem_controlWrites]
  refine ⟨_, ExactRun.ofBlock pairOps safe writes, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp [pairOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, side,
      live.one, live.count]
  rw [← div] at sub
  simpa using sub

/-- Compute the two absolute row bases. For zero stride these are the
original pointers, possibly equal to the exclusive end of the window. -/
theorem row_exact (i j : Fin T) {k : ℕ} (lay : TileLayout W p q out T d)
    (args : TileArgs p q out T d m) (live : Outer m k)
    (hi : m 27 = (i.val : ℤ)) (hj : m 28 = (j.val : ℤ)) :
    ∃ u, ExactRun W (block rowOps) m u 4 controlWrites ∧ Outer u k ∧
      u 27 = ((p + i.val*d : ℕ) : ℤ) ∧ u 28 = ((q + j.val*d : ℕ) : ℤ) := by
  have room := lay.room
  have px := (lay.rows i j).pEnd
  have qy := (lay.rows i j).qEnd
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wq : addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have wd : addressBits d ≤ (W.env 0).width := address_word (i := d) (by omega)
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (i.isLt.le.trans lay.side_bound)
  have wj : addressBits j.val ≤ (W.env 0).width := address_word (j.isLt.le.trans lay.side_bound)
  have wx : bits ((i.val : ℤ) * d) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have wy : bits ((j.val : ℤ) * d) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have safe : safeBlock W rowOps m := by
    simp [rowOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, args.left, args.right, args.dim, hi, hj,
      wp, wq, wd, wi, wj, wx, wy]
    omega
  have writes : writesIn controlWrites rowOps m := by
    simp [rowOps, writesIn, Named.Op.lower, Op.writeAddress, mem_controlWrites]
  refine ⟨_, ExactRun.ofBlock rowOps safe writes, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp [rowOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      args.left, args.right, args.dim, hi, hj, live.one, live.count]

/-- The store overwrites a single unrestricted destination. Its narrower
frame also preserves the just-returned scalar and both row pointers. -/
theorem put_exact {a : ℤ} (k : Fin (T*T)) (lay : TileLayout W p q out T d)
    (dest : m 204 = (out : ℤ)) (count : m 26 = (k.val : ℤ))
    (acc : m 22 = a) (wa : bits a ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block putOps) m u 2 {29, out + k.val} ∧
      u 29 = ((out + k.val : ℕ) : ℤ) ∧ u (out + k.val) = a := by
  obtain ⟨lo, hi⟩ := lay.slot k
  have ne : 29 ≠ out + k.val := by omega
  have wo : addressBits out ≤ (W.env 0).width := address_word (i := out) (by omega)
  have wk : addressBits k.val ≤ (W.env 0).width := address_word (i := k.val) (by omega)
  have addr : bits ((out : ℤ) + k.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hi.le
  have eff : ((out : ℤ) + k.val).toNat = out + k.val := by omega
  have safe : safeBlock W putOps m := by
    simp [putOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, dest, count, acc, wa, wo, wk, addr, eff]
    omega
  have writes : writesIn {29, out + k.val} putOps m := by
    simp [putOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval,
      Finsupp.update_apply, dest, count, eff]
  refine ⟨_, ExactRun.ofBlock putOps safe writes, ?_, ?_⟩ <;>
    simp [putOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, dest,
      count, acc, eff, ne]

#print axioms pair_exact
#print axioms row_exact
#print axioms put_exact

end CVPRelease.Edge
