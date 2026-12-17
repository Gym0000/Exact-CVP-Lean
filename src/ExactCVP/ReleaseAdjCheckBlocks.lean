import ExactCVP.ReleaseAdjCheckCode

/-! # Entry, indirect loads, signed arithmetic and cursor motion -/

namespace CVPRelease.AdjCheck

open LinftySVP.Algorithm (bits addressBits Memory bits_mul_bound bits_add_bound)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open CacheRAM (diagonals predecessors targets cells)
open Edge (ExactRun)

variable {n a w k : ℕ} {s : Memory} {C : Cache n} {W : Window}

theorem init_exact (lay : Layout W a n w) (h : Input a C s) :
    ∃ u, ExactRun W (block initOps) s u 9 writes ∧ Tracking a C n u := by
  have room := lay.room
  have top := lay.top
  unfold cells at top
  have wn : addressBits n ≤ (W.env 0).width := address_word lay.count
  have wa : addressBits a ≤ (W.env 0).width := address_word (i := a) (by omega)
  have ws : bits ((n : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have wt : bits ((a : ℤ)+n*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by omega)
  have wd : bits ((a : ℤ)+n*n+n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
    exact address_word (by omega)
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W initOps s := by
    simp [initOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.count, h.base, wn, wa, ws, wt, wd, one,
      show bits (0 : ℤ) = 0 from rfl]
    omega
  have wr : writesIn writes initOps s := by
    simp [initOps, writesIn, Named.Op.lower, writeAddress, mem_writes]
  have path := ExactRun.ofBlock initOps safe wr
  refine ⟨_, path, h.keep lay.high path.frame, ?_, ?_⟩
  · rw [Nat.sub_self]
    constructor <;> simp [initOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      h.count, h.base, predecessors, diagonals, targets, previous]
  · rw [Nat.sub_self]
    constructor
    · simp [initOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, scan]
    · simp [scan]

def fetchWrites : Finset ℕ := {26,27,28,29}

/-- The two loaded values are allowed to have either sign. No bound on a
previous register value is used before its defining write. -/
theorem fetch_exact {d b : ℕ} (j : Fin n) (ld : 257 ≤ d) (db : d < b) (top : b < W.hi)
    (ptrD : s 22 = (d : ℤ)) (ptrB : s 23 = (b : ℤ))
    (oldD : s 24 = previous (diag C) j.val) (oldB : s 25 = previous C.before j.val)
    (newD : s d = diag C j) (newB : s b = C.before j)
    (fit : Fits w C) (width : 2*w+2 ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block fetchOps) s u 6 fetchWrites ∧
      u 26 = diag C j ∧ u 27 = C.before j ∧ u 28 = gap C j := by
  have wd : addressBits d ≤ (W.env 0).width := address_word (i := d) (by omega)
  have wb : addressBits b ≤ (W.env 0).width := address_word top.le
  have ne : b ≠ 26 := by omega
  have h₁ := previous_bits fit.diagonal j.val
  have h₂ := previous_bits fit.before j.val
  have h₃ := fit.diagonal j
  have h₄ := fit.before j
  have left := (bits_mul_bound _ _).trans (Nat.add_le_add h₁ h₄)
  have right := (bits_mul_bound _ _).trans (Nat.add_le_add h₃ h₂)
  have dbl := bits_add_bound _ _ right right
  have safe : safeBlock W fetchOps s := by
    simp [fetchOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, ptrD, ptrB, oldD, oldB, newD, newB, ne, wd, wb]
    omega
  have wr : writesIn fetchWrites fetchOps s := by
    simp [fetchOps, writesIn, Named.Op.lower, writeAddress, fetchWrites]
  refine ⟨_, ExactRun.ofBlock fetchOps safe wr, ?_, ?_, ?_⟩ <;>
    simp [fetchOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      ptrD, ptrB, oldD, oldB, newD, newB, ne, gap]

theorem fetch_row (lay : Layout W a n w) (fit : Fits w C) (h : Input a C s)
    (j : Fin n) (cur : Cursor a C j.val k s) :
    ∃ u, ExactRun W (block fetchOps) s u 6 fetchWrites ∧
      u 26 = diag C j ∧ u 27 = C.before j ∧ u 28 = gap C j := by
  have low := lay.high
  have top := lay.top
  unfold cells at top
  apply fetch_exact j _ _ _ cur.ptrD cur.ptrB cur.oldD cur.oldB (h.cache.diag j)
    (h.cache.prev j) fit lay.width
  all_goals simp only [diagonals, predecessors, targets]; omega

def advanceWrites : Finset ℕ := {20,22,23,24,25}

theorem advance_exact (lay : Layout W a n w) (fit : Fits w C) (j : Fin n) (hk : k < n)
    (cur : Cursor a C j.val (k+1) s) (d : s 26 = diag C j) (b : s 27 = C.before j) :
    ∃ u, ExactRun W (block advanceOps) s u 5 advanceWrites ∧ Cursor a C (j.val+1) k u := by
  have room := lay.room
  have width := lay.width
  have top := lay.top
  unfold cells at top
  have wd : bits ((diagonals a n : ℤ)+j.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by unfold diagonals targets; omega)
  have wb : bits ((predecessors a n : ℤ)+j.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by unfold predecessors diagonals targets; omega)
  have wk : bits ((k : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (hk.trans_le lay.count)
  have := fit.diagonal j
  have := fit.before j
  have safe : safeBlock W advanceOps s := by
    simp [advanceOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, d, b, cur.one, cur.left, cur.ptrD, cur.ptrB,
      wd, wb, wk]
    omega
  have wr : writesIn advanceWrites advanceOps s := by
    simp [advanceOps, writesIn, Named.Op.lower, writeAddress, advanceWrites]
  refine ⟨_, ExactRun.ofBlock advanceOps safe wr, ?_⟩
  constructor <;> simp [advanceOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    d, b, cur.one, cur.left, cur.ptrD, cur.ptrB, previous_eq, add_assoc]

#print axioms init_exact
#print axioms fetch_exact
#print axioms fetch_row
#print axioms advance_exact
end CVPRelease.AdjCheck
