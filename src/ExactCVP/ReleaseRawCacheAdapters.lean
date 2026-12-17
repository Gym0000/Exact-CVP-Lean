import ExactCVP.ReleaseRawCacheCode

/-! # Executions and operand bounds of both register adapters -/

namespace CVPRelease.RawCache

open LinftySVP.Algorithm (bits addressBits Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column)
open Edge (ExactRun)

variable {W : Window} {x u f m n w a : ℕ} {D : ℤ} {s : Memory}
  {X : Data m n} {y : Column m}

/-- The updated portion of the flag header. -/
structure Copied (x u f : ℕ) (s : Memory) : Prop where
  cols : s 244 = (x : ℤ)
  change : s 245 = (u : ℤ)
  free : s 246 = (f : ℤ)

structure Prepared (x u f : ℕ) (D : ℤ) (X : Data m n) (y : Column m) (s : Memory) : Prop where
  pointers : Copied x u f s
  initial : CacheRAM.Initial f x (base f m n) D X y s

/-- The three arguments expected by the next program. -/
structure Next (n a : ℕ) (s : Memory) : Prop where
  rank : s 230 = (n : ℤ)
  cache : s 231 = (a : ℤ)
  dest : s 232 = ((a + CacheRAM.cells n : ℕ) : ℤ)

theorem setup_safe (lay : CacheRAM.Layout W f x (base f m n) m n)
    (uf : u ≤ f) (h : Registers x u f m n D s) (den : bits D ≤ (W.env 0).width) :
    safeBlock W setupOps s := by
  have room := lay.room
  have pe := lay.pEnd
  have qe := lay.qEnd
  have top := lay.top
  unfold CacheRAM.cells at top
  have wx : addressBits x ≤ (W.env 0).width := address_word (i := x) (by omega)
  have wu : addressBits u ≤ (W.env 0).width := address_word (i := u) (by omega)
  have wf : addressBits f ≤ (W.env 0).width := address_word (i := f) (by omega)
  have wm : addressBits m ≤ (W.env 0).width := address_word lay.dim
  have wn : addressBits n ≤ (W.env 0).width := address_word lay.count
  have w1 : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have succ : bits ((n : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have len : bits (((n : ℤ)+1)*m) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ, ← Nat.cast_mul]
    exact address_word (i := (n+1)*m) (by omega)
  simp [setupOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
    memoryAddresses, Finsupp.update_apply, h.cols, h.change, h.free, h.rank, h.rows, h.den,
    wx, wu, wf, wm, wn, w1, den, succ, len]
  omega

theorem setup_exact (h : Input x u f D X y s) (hd : bits D ≤ w) :
    ∃ r, ExactRun (window f m n w) (block setupOps) s r 12 setupWrites ∧
      Prepared x u f D X y r := by
  have uf : u ≤ f := (Nat.le_add_right ..).trans h.layout.transform
  have safe := setup_safe (h.layout.cache w) uf h.regs (den_fits f m n hd)
  have wr : writesIn setupWrites setupOps s := by
    simp [setupOps, writesIn, Named.Op.lower, writeAddress, setupWrites]
  have path := ExactRun.ofBlock setupOps safe wr
  have hx := h.layout.high
  have packed : GramRAM.Packed (evalBlock setupOps s) x X y := by
    intro j hj i
    refine (path.frame _ ?_).trans (h.packed j hj i)
    simp only [setupWrites, Finset.mem_union, Finset.mem_insert, mem_rg]
    omega
  refine ⟨_, path, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, packed⟩, ?_, ?_⟩ <;>
    simp [setupOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      h.regs.cols, h.regs.change, h.regs.free, h.regs.rank, h.regs.rows, h.regs.den, base]

theorem finish_safe (lay : CacheRAM.Layout W f x a m n)
    (count : s 216 = (n : ℤ)) (ptr : s 230 = (a : ℤ)) :
    safeBlock W finishOps s := by
  have room := lay.room
  have top := lay.top
  have low := lay.low
  unfold CacheRAM.cells at top
  have wn : addressBits n ≤ (W.env 0).width := address_word lay.count
  have wa : addressBits a ≤ (W.env 0).width := address_word (i := a) (by omega)
  have w3 : bits (3 : ℤ) ≤ (W.env 0).width := address_word (i := 3) (by omega)
  have w1 : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have inc : bits ((a : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have plus : bits ((n : ℤ)+3) ≤ (W.env 0).width := by
    exact_mod_cast address_word (w := W) (i := n+3) (by omega)
  have prod : bits ((n : ℤ)*(n+3)) ≤ (W.env 0).width := by
    have bd : n*(n+3) ≤ W.hi := by rw [Nat.mul_add, Nat.mul_comm n 3]; omega
    simpa using address_word bd
  simp [finishOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
    memoryAddresses, Finsupp.update_apply, count, ptr, wa, wn, inc, plus, prod, w3, w1]
  omega

theorem finish_exact (lay : CacheRAM.Layout W f x a m n)
    (count : s 216 = (n : ℤ)) (ptr : s 230 = (a : ℤ)) :
    ∃ v, ExactRun W (block finishOps) s v 8 finishWrites ∧ Next n a v := by
  have wr : writesIn finishWrites finishOps s := by
    simp [finishOps, writesIn, Named.Op.lower, writeAddress, finishWrites]
  refine ⟨_, ExactRun.ofBlock finishOps (finish_safe lay count ptr) wr, ?_, ?_, ?_⟩ <;>
    simp [finishOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, count, ptr,
      CacheRAM.cells]
  ring

#print axioms setup_safe
#print axioms setup_exact
#print axioms finish_safe
#print axioms finish_exact

end CVPRelease.RawCache
