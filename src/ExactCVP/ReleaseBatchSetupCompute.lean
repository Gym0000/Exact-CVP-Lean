import ExactCVP.ReleaseBatchSetupCode

/-! Straight-line address calculations on either side of the unit writer. -/
namespace CVPRelease.BatchSetup

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)
open Spec (Basis svpBits)
open MatVec (Mat)

variable {x free m r n w l : ℕ} {e : ℤ} {X : Mat m r} {Q : Basis m r}
    {s u v : Memory} {W : Window}

structure UnitArgs (free m r n : ℕ) (s : Memory) : Prop where
  zero : s 222 = 0
  shots : s 126 = (k n : ℤ)
  rank : s 211 = (r : ℤ)
  base : s 214 = (a free m r n : ℤ)

theorem begin_exact (h : Registers x free m r n e s) (hi : 258 ≤ free)
    (cap : a free m r n ≤ W.hi) :
    ∃ u, ExactRun W (block beginOps) s u 7 beginWrites ∧ UnitArgs free m r n u := by
  unfold a score k at cap
  have wm : addressBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have wr : addressBits r ≤ (W.env 0).width := address_word (i := r) (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word (i := n) (by omega)
  have wq : addressBits free ≤ (W.env 0).width := address_word (i := free) (by omega)
  have wt : bits 3 ≤ (W.env 0).width := address_word (i := 3) (by omega)
  have wk : bits ((n : ℤ)+3) ≤ (W.env 0).width := by
    exact_mod_cast (address_word (w := W) (i := n+3) (by omega))
  have ws : bits ((free : ℤ)+m) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have wa : bits ((free : ℤ)+m+r) ≤ (W.env 0).width := by
    rw [← Nat.cast_add, ← Nat.cast_add]
    exact address_word (by omega)
  have safe : safeBlock W beginOps s := by
    simp [beginOps, safeBlock, safeOp, lower, instruction, eval, operands, memoryAddresses,
      Finsupp.update_apply, h.rows, h.cols, h.next, h.original, wm, wr, wn, wq, wt, wk, ws, wa]
    omega
  have wrs : writesIn beginWrites beginOps s := by
    simp [beginOps, beginWrites, writesIn, lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock beginOps safe wrs, ?_⟩
  constructor <;> simp [beginOps, evalBlock, lower, eval, Finsupp.update_apply, h.rows,
    h.cols, h.next, h.original, a, score, k]

structure WireArgs (free m r n : ℕ) (s : Memory) : Prop where
  right : s 233 = (a free m r n : ℤ)
  saved : s 226 = (a free m r n : ℤ)
  dest : s 234 = (fields free m r n : ℤ)
  wire : s 204 = (p free m r n : ℤ)

theorem link_exact (rows : s 230 = (m : ℤ)) (cols : s 231 = (r : ℤ))
    (zero : s 222 = 0) (base : s 214 = (a free m r n : ℤ))
    (count : s 215 = ((r+k n : ℕ) : ℤ)) (hi : 258 ≤ free)
    (cap : p free m r n ≤ W.hi) :
    ∃ u, ExactRun W (block linkOps) s u 9 linkWrites ∧ WireArgs free m r n u := by
  have low : free + m + (r+k n) = a free m r n := (Nat.add_assoc ..).symm
  unfold p fields QueryRAM.count at cap
  have wm : addressBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have wr : addressBits r ≤ (W.env 0).width := address_word (i := r) (by omega)
  have wa : addressBits (a free m r n) ≤ (W.env 0).width :=
    address_word (i := a free m r n) (by omega)
  have wt : bits 2 ≤ (W.env 0).width := address_word (i := 2) (by omega)
  have wc : bits ((r : ℤ)+k n) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have wh : bits (((r : ℤ)+k n)*r) ≤ (W.env 0).width := by
    rw [← Nat.cast_add, ← Nat.cast_mul]
    exact address_word (by omega)
  have wf : bits ((a free m r n : ℤ)+((r : ℤ)+k n)*r) ≤ (W.env 0).width := by
    rw [← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by omega)
  have wd : bits ((m : ℤ)*r) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have ww : bits ((m : ℤ)*r + (m : ℤ)*r) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by omega)
  have wp : bits (2 + ((m : ℤ)*r + (m : ℤ)*r)) ≤ (W.env 0).width := by
    exact_mod_cast (address_word (w := W) (i := 2+(m*r+m*r)) (by omega))
  have safe : safeBlock W linkOps s := by
    simp [linkOps, safeBlock, safeOp, lower, instruction, eval, operands, memoryAddresses,
      Finsupp.update_apply, rows, cols, zero, base, count, wm, wr, wa, wt, wc, wh, wf, wd, ww, wp]
    omega
  have wrs : writesIn linkWrites linkOps s := by
    simp [linkOps, linkWrites, writesIn, lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock linkOps safe wrs, ?_⟩
  constructor <;> simp [linkOps, evalBlock, lower, eval, Finsupp.update_apply,
    rows, cols, zero, base, count, p, fields, QueryRAM.count, two_mul]

#print axioms begin_exact
#print axioms link_exact

end CVPRelease.BatchSetup
