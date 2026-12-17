import ExactCVP.ReleaseColumnRAMGather

/-!
# Address arithmetic for a rectangular integer table

The rank may be larger than the entire data region when there are no rows.
Only its binary width is needed for the multiplication in the setup block.
-/

namespace CVPRelease.ColumnRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)

variable {W : Window} {v u : Memory} {m n p q k : ℕ}

structure Layout (W : Window) (p m n : ℕ) : Prop where
  high : 257 < p
  stop : p+(m*n+m)+(m*n+m) ≤ W.hi
  rank : n.size ≤ W.width

structure Args (p m n : ℕ) (v : Memory) : Prop where
  cols : v 200 = ↑n
  rows : v 204 = ↑m
  base : v 206 = ↑p

/-- Output registers for both representations of the same signed table. -/
structure Pointers (p q m n : ℕ) (v : Memory) : Prop where
  count : v 213 = ↑(m*n)
  rowTarget : v 214 = ↑(p+m*n)
  columns : v 215 = ↑q
  target : v 216 = ↑(q+n*m)
  next : v 217 = ↑(q+(m*n+m))

theorem env_width (W : Window) : W.width ≤ (W.env 0).width := by
  simp only [Window.env]
  omega

theorem Layout.room (h : Layout W p m n) : 256 < W.hi := by
  have := h.high
  have := h.stop
  omega

theorem pointer_trace (lay : Layout W p m n) (args : Args p m n v) :
    ∃ u, Trace W (block pointerOps) v u 5 pointerWrites ∧ Pointers p (p+(m*n+m)) m n u := by
  have bound := lay.stop
  have room := lay.room
  have wm : addressBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have wn : addressBits n ≤ (W.env 0).width := lay.rank.trans (env_width _)
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wc : bits ((m : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have wr : bits ((p : ℤ) + (m:ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by omega)
  have wq : bits ((p : ℤ) + (m:ℤ)*n + m) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
    exact address_word (by omega)
  have wt : bits ((p : ℤ) + (m:ℤ)*n + m + (m:ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add]
    exact address_word (by omega)
  have safe : safeBlock W pointerOps v := by
    simp [pointerOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, args.cols, args.rows, args.base,
      wm, wn, wp, wc, wr, wq, wt]
    omega
  have written : writesIn pointerWrites pointerOps v := by
    simp [pointerOps, writesIn, Named.Op.lower, writeAddress, pointerWrites]
  refine ⟨_, Trace.ofBlock _ safe written, ?_⟩
  constructor <;>
    simp [pointerOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      args.cols, args.rows, args.base, add_assoc, Nat.mul_comm n m]

/-- The dividend is a *destination* index. This direction makes completed
output cells into a suffix even when the input has a different stride. -/
def sourceOffset (i : Fin (n*m)) := i.modNat.val*n + i.divNat.val

theorem source_bound (i : Fin (n*m)) : sourceOffset i < m*n :=
  Edge.flat_bound i.modNat i.divNat

theorem decode (i : Fin (n*m)) :
    0 < m ∧ (i.val : ℤ) / m = (i.divNat.val : ℤ) ∧
      (i.val : ℤ) % m = (i.modNat.val : ℤ) :=
  ⟨Nat.zero_lt_of_lt i.modNat.isLt, (Int.natCast_ediv ..).symm, (Int.natCast_emod ..).symm⟩

theorem matrix_trace (i : Fin (n*m)) (lay : Layout W p m n)
    (args : Args p m n v) (hq : q = p+(m*n+m)) (base : v 215 = ↑q)
    (live : Live v (i.val+1)) :
    ∃ u, Trace W (block matrixOps) v u 7 work ∧ Live u i.val ∧
      Addresses u (p+sourceOffset i) (q+i.val) := by
  obtain ⟨_, div, rem⟩ := decode i
  have room := lay.room
  have bound := lay.stop
  have src : i.modNat.val*n + i.divNat.val < m*n := source_bound i
  have dst := i.isLt.trans_eq (Nat.mul_comm n m)
  have wm : addressBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have wn : addressBits n ≤ (W.env 0).width := lay.rank.trans (env_width _)
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wq : addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have wk : addressBits i.val ≤ (W.env 0).width := address_word (i := i.val) (by omega)
  have wc : bits ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wd : bits ((i.val : ℤ) / m) ≤ (W.env 0).width := by
    rw [div]
    exact address_word (by omega)
  have wr : bits ((i.val : ℤ) % m) ≤ (W.env 0).width := by
    rw [rem]
    exact address_word (i.modNat.isLt.le.trans (by omega))
  have wx : bits ((i.val : ℤ) % m * n) ≤ (W.env 0).width := by
    rw [rem, ← Nat.cast_mul]
    exact address_word (by omega)
  have ws : bits ((i.val : ℤ) % m * n + (i.val : ℤ) / m) ≤ (W.env 0).width := by
    rw [rem, div, ← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by omega)
  have safe : safeBlock W matrixOps v := by
    simp [matrixOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, args.cols, args.rows, args.base, base,
      live.one, live.count, wm, wn, wp, wq, wk, wc, one, wd, wr, wx, ws]
    omega
  have written : writesIn work matrixOps v := by
    simp [matrixOps, writesIn, Named.Op.lower, writeAddress, mem_work]
  refine ⟨_, Trace.ofBlock _ safe written, ⟨?_,?_⟩, ⟨?_,?_⟩⟩ <;>
    simp [matrixOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      args.cols, args.rows, args.base, base, live.one, live.count, sourceOffset]

theorem target_trace (i : Fin m) (room : 256 < W.hi) (hp : p+m ≤ W.hi) (hq : q+m ≤ W.hi)
    (src : v 214 = ↑p) (dst : v 216 = ↑q) (live : Live v (i.val+1)) :
    ∃ u, Trace W (block targetOps) v u 3 work ∧ Live u i.val ∧ Addresses u (p+i.val) (q+i.val) := by
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wq : addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (i := i.val) (by omega)
  have wc : bits ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W targetOps v := by
    simp [targetOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, src, dst, live.one, live.count, wp, wq, wi, wc, one]
    omega
  have written : writesIn work targetOps v := by
    simp [targetOps, writesIn, Named.Op.lower, writeAddress, mem_work]
  refine ⟨_, Trace.ofBlock _ safe written, ⟨?_,?_⟩, ⟨?_,?_⟩⟩ <;>
    simp [targetOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      src, dst, live.one, live.count]

#print axioms pointer_trace
#print axioms matrix_trace
#print axioms target_trace
end CVPRelease.ColumnRAM
