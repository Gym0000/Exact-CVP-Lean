import ExactCVP.ReleaseShearMatrixRAMTrace

/-! # Computing the cycle quotient and remainder -/

namespace CVPRelease.ShearMatrixRAM

open CVP.BinaryFiber CVP.CircleKeys
open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun Observed Log)
open Chunks (Access Follows indirect blockLog)

variable {a : Request} {W : Window} {s u : Memory}

def sizeOps : Ops :=
  [.const r[22] 1, .const r[23] 15, .mul r[24] r[23] r[210],
   .add r[25] r[24] r[211], .mul r[26] r[24] r[211], .mul r[27] r[25] r[25]]

/-- The quotient 1/(J+1) detects level zero without a special control path. -/
def blockOps : Ops :=
  [.add r[28] r[212] r[22], .ediv r[28] r[22] r[28], .sub r[28] r[22] r[28],
   .const r[29] 12, .mul r[28] r[28] r[29], .add r[28] r[212] r[28]]

def cycleOps : Ops :=
  [.emod r[29] r[28] r[23], .mul r[29] r[29] r[210], .ediv r[20] r[28] r[23],
   .const r[21] 1]

structure Sizes (a : Request) (s : Memory) extends Input a s where
  one : s 22 = 1
  divisor : s 23 = 15
  rows : s 24 = (a.rows : ℤ)
  dimN : s 25 = (a.n : ℤ)
  area : s 26 = (a.area : ℤ)
  cells : s 27 = (a.cells : ℤ)

theorem Sizes.frame {E : Finset ℕ} (h : Sizes a s) (l : Layout a W)
    (sub : E ⊆ scratch) (keep : ∀ i, 22 ≤ i → i ≤ 27 → i ∉ E) (f : SameOutside E s u) :
    Sizes a u :=
  ⟨h.toInput.frame l (f.mono (sub.trans scratch_sub)),
   (f _ (keep 22 (by decide) (by decide))).trans h.one,
   (f _ (keep 23 (by decide) (by decide))).trans h.divisor,
   (f _ (keep 24 (by decide) (by decide))).trans h.rows,
   (f _ (keep 25 (by decide) (by decide))).trans h.dimN,
   (f _ (keep 26 (by decide) (by decide))).trans h.area,
   (f _ (keep 27 (by decide) (by decide))).trans h.cells⟩

theorem small {i : ℕ} (hi : i ≤ W.hi) : addressBits i ≤ (W.env 0).width :=
  address_word hi

theorem Layout.one (l : Layout a W) : bits 1 ≤ (W.env 0).width :=
  show 1 ≤ _ by have := l.wide; omega

theorem Layout.fifteen (l : Layout a W) : bits 15 ≤ (W.env 0).width :=
  show 4 ≤ _ by have := l.wide; omega

theorem Layout.row_le (l : Layout a W) : a.rows ≤ W.hi :=
  (Nat.le_add_right ..).trans l.n_le

theorem Layout.wd (l : Layout a W) : addressBits a.d ≤ (W.env 0).width := by
  have := l.row_le
  unfold Request.rows at this
  exact small (by omega)

theorem size_run (l : Layout a W) (h : Input a s) :
    ∃ u, Trace W (block sizeOps) s u 6 scratch (idle 6) ∧ Sizes a u := by
  have room := l.room
  have wm := small (W := W) (i := a.m) ((Nat.le_add_left ..).trans l.n_le)
  have wr := address_word l.row_le
  have wn := address_word l.n_le
  simp only [Request.n, Request.rows, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at wr wn
  have safe : safeBlock W sizeOps s := by
    simp [sizeOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, h.dim, h.cols, l.wd, wm, wr, wn,
      l.fifteen]
    have := l.wide
    omega
  have wrt : writesIn scratch sizeOps s := by
    simp [sizeOps, writesIn, Named.Op.lower, writeAddress, mem_scratch]
  have tr := Trace.ofOps sizeOps safe wrt (l := idle 6) (by rfl)
  refine ⟨_,tr,h.frame l (tr.frame.mono scratch_sub),?_,?_,?_,?_,?_,?_⟩ <;>
    simp [sizeOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.dim, h.cols,
      Request.n, Request.cells, Request.area, Request.rows]

def bonus (j : ℕ) : ℤ := 1 - 1 / ((j : ℤ)+1)

theorem bonus_eq (j : ℕ) : bonus j = if j = 0 then 0 else 1 := by
  unfold bonus
  cases j with
  | zero => decide
  | succ j =>
    rw [Int.ediv_eq_zero_of_lt (by decide) (by omega)]
    simp

theorem blocks_eq (j : ℕ) : (j : ℤ) + bonus j * 12 = (blocks j : ℤ) := by
  rw [bonus_eq]
  cases j <;> simp [blocks]; omega

theorem block_run (l : Layout a W) (h : Sizes a s) :
    ∃ u, Trace W (block blockOps) s u 6 scratch (idle 6) ∧ Sizes a u ∧
      u 28 = (blocks a.J : ℤ) := by
  have room := l.room
  have wide := l.wide
  have wj : addressBits a.J ≤ (W.env 0).width := (Setup.size_self _).trans (by omega)
  have wc : bits ((a.J : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ, Setup.bits_nat]
    exact (Setup.size_self _).trans (by omega)
  have wq : bits (1/((a.J : ℤ)+1)) ≤ (W.env 0).width := by
    by_cases hz : a.J = 0
    · simpa [hz] using l.one
    · rw [Int.ediv_eq_zero_of_lt (by decide) (by omega)]
      exact Nat.zero_le _
  have wb : bits (bonus a.J) ≤ (W.env 0).width := by
    rw [bonus_eq]
    split
    · exact Nat.zero_le _
    · exact l.one
  have w12 : bits 12 ≤ (W.env 0).width := show 4 ≤ _ by omega
  have wm : bits (bonus a.J * 12) ≤ (W.env 0).width := by
    rw [bonus_eq]
    split
    · rw [zero_mul]; exact Nat.zero_le _
    · rw [one_mul]; exact w12
  unfold bonus at wb wm
  have safe : safeBlock W blockOps s := by
    simp [blockOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, h.level, h.one, wj, wc, wq, wb, w12, wm]
    omega
  have wrt : writesIn {28,29} blockOps s := by
    simp [blockOps, writesIn, Named.Op.lower, writeAddress]
  have tr := Trace.ofOps blockOps safe wrt (l := idle 6) (by rfl)
  have sub : ({28,29} : Finset ℕ) ⊆ scratch := by decide
  refine ⟨_,tr.enlarge sub,h.frame l sub (by intro i lo hi; simp; omega) tr.frame,?_⟩
  simpa [blockOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.level,
    h.one, bonus] using blocks_eq a.J

structure Prepared (a : Request) (s : Memory) extends Sizes a s where
  cut : s 29 = a.cut

theorem cycle_run (l : Layout a W) (h : Sizes a s) (count : s 28 = (blocks a.J : ℤ)) :
    ∃ u, Trace W (block cycleOps) s u 4 scratch (idle 4) ∧ Prepared a u ∧
      u 20 = (a.exponent : ℤ) ∧ u 21 = 1 := by
  have room := l.room
  have wide := l.wide
  have bound : blocks a.J ≤ a.J+12 := by cases a.J <;> simp [blocks]
  have wb : addressBits (blocks a.J) ≤ (W.env 0).width := (Setup.size_self _).trans (by omega)
  have wr : bits ((blocks a.J : ℤ) % 15) ≤ (W.env 0).width := by
    have ww := (Setup.size_self (blocks a.J % 15)).trans
      (show blocks a.J % 15 ≤ (W.env 0).width by omega)
    simpa [Int.natCast_emod] using
      (show bits (((blocks a.J % 15 : ℕ) : ℤ)) ≤ (W.env 0).width from ww)
  have safe : safeBlock W cycleOps s := by
    simp [cycleOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, count, h.divisor, h.dim, wb, wr, l.wd,
      l.fifteen]
    omega
  have wrt : writesIn {20,21,29} cycleOps s := by
    simp [cycleOps, writesIn, Named.Op.lower, writeAddress]
  have tr := Trace.ofOps cycleOps safe wrt (l := idle 4) (by rfl)
  have sub : ({20,21,29} : Finset ℕ) ⊆ scratch := by decide
  refine ⟨_,tr.enlarge sub,⟨h.frame l sub (by intro i lo hi; simp; omega) tr.frame,?_⟩,?_,?_⟩ <;>
    simp [cycleOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, count, h.divisor,
      h.dim, Request.cut, Request.exponent, Int.natCast_emod, Int.natCast_ediv]

end CVPRelease.ShearMatrixRAM

