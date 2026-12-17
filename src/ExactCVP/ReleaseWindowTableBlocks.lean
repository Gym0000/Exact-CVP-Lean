import ExactCVP.ReleaseWindowTableGather

/-! # Derivation of the shape, multiplier and pointers from the cut -/

namespace CVPRelease.WindowTable

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (projected scale)
open Spec (Basis Coeff)
open WeightJoin (targetBase rowBase scoreBase precision)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open Edge (ExactRun)
open ColumnRAM (Args env_width)

variable {W : Window} {v u : Memory} {a c f m n k w h p q N : ℕ}
    {X : Data m n} {y : Column m} {D : ℤ}

def shapeRegs : Finset ℕ := {234,200,204,206,230,231}
def pointerRegs : Finset ℕ := {213,214,215,216,232}
def childRegs : Finset ℕ := {214,216,213,239}

/-- Retain the actual Gram multiplier before 214 becomes a source pointer. -/
theorem shape_exact (lay : GramRAM.GramLayout W f a m n) (hk : k ≤ n)
    (done : CutGram.Computed f a w X y k v) (den : v 243 = D)
    (hd : bits D ≤ W.width) (wide : GramActual.field m n w ≤ W.width) :
    ∃ u, ExactRun W (block shapeOps) v u 6 shapeRegs ∧
      Args (f+k*m) (n-k) m u ∧ u 230 = (m : ℤ) ∧ u 231 = ↑(n-k) ∧
      u 234 = scale X y D k := by
  have s := done.final
  have room := lay.room
  have bound := lay.pEnd
  rw [Nat.succ_mul] at bound
  have off := Nat.mul_le_mul_right m hk
  have wm : addressBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have wh : addressBits (n-k) ≤ (W.env 0).width := address_word ((Nat.sub_le n k).trans lay.count)
  have wp : bits ((f : ℤ)+k*m) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by omega)
  have wd := hd.trans (env_width _)
  have we := done.magnitude.1.trans (wide.trans (env_width _))
  have safe : safeBlock W shapeOps v := by
    simp [shapeOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, done.exhausted, den, s.dim, s.pivot, s.count,
      s.denom, wd, we, wm, wh, wp]
    omega
  have wr : writesIn shapeRegs shapeOps v := by
    simp [shapeOps, writesIn, shapeRegs, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp [shapeOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, scale,
      done.exhausted, den, s.dim, s.pivot, s.count, s.denom, mul_comm D]

structure Pointers (p q m h : ℕ) (v : Memory) : Prop where
  len : v 213 = ↑(m*h)
  fromTarget : v 214 = ↑(p+m*h)
  dst : v 215 = ↑q
  toTarget : v 216 = ↑(targetBase q m h)
  published : v 232 = ↑q

theorem pointer_exact (hp : 256 < p) (hq : q = p+m*h+m) (hh : h ≤ W.hi)
    (top : rowBase q m h ≤ W.hi) (args : Args p h m v) (zero : v 217 = 0) :
    ∃ u, ExactRun W (block pointerOps) v u 5 pointerRegs ∧ Pointers p q m h u := by
  unfold rowBase targetBase at top
  have wm : addressBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have wh : addressBits h ≤ (W.env 0).width := address_word hh
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wc : bits ((m : ℤ)*h) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have wt : bits ((p : ℤ)+m*h) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by omega)
  have wq : bits ((p : ℤ)+m*h+m) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
    exact address_word (by omega)
  have safe : safeBlock W pointerOps v := by
    simp [pointerOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, args.cols, args.rows, args.base, zero,
      wm, wh, wp, wc, wt, wq]
    omega
  have wr : writesIn pointerRegs pointerOps v := by
    simp [pointerOps, writesIn, pointerRegs, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  constructor <;> simp [pointerOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    args.cols, args.rows, args.base, zero, hq, targetBase]

theorem child_exact (hc : 256 < c) (sep : c + N*h ≤ q) (hh : h ≤ W.hi)
    (top : scoreBase q m h N ≤ W.hi) (hw : N.size ≤ W.width)
    (zero : v 217 = 0) (src : v 244 = ↑c) (dst : v 216 = ↑(targetBase q m h))
    (dim : v 230 = ↑m) (stride : v 231 = ↑h) (len : v 233 = ↑N) :
    ∃ u, ExactRun W (block childOps) v u 4 childRegs ∧
      u 214 = ↑c ∧ u 216 = ↑(rowBase q m h) ∧ u 213 = ↑(N*h) ∧
      u 239 = ↑(scoreBase q m h N) := by
  unfold scoreBase rowBase targetBase at top
  have wm : addressBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have wh : addressBits h ≤ (W.env 0).width := address_word hh
  have wn : addressBits N ≤ (W.env 0).width := hw.trans (env_width _)
  have wc : addressBits c ≤ (W.env 0).width := address_word (i := c) (by omega)
  have wt : bits ((q : ℤ)+m*h) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by omega)
  have wr : bits ((q : ℤ)+m*h+m) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
    exact address_word (by omega)
  have wl : bits ((N : ℤ)*h) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have safe : safeBlock W childOps v := by
    simp [childOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, zero, src, dst, dim, stride, len, targetBase,
      wm, wh, wn, wc, wt, wr, wl]
    omega
  have write : writesIn childRegs childOps v := by
    simp [childOps, writesIn, childRegs, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe write, ?_, ?_, ?_, ?_⟩ <;>
    simp [childOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, zero,
      src, dst, dim, stride, len, scoreBase, rowBase, targetBase]

#print axioms shape_exact
#print axioms pointer_exact
#print axioms child_exact

end CVPRelease.WindowTable
