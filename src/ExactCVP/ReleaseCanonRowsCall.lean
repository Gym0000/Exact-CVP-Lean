import ExactCVP.ReleaseCanonRowsCopy

/-! # A paid wrapper around DenomRAM -/

namespace CVPRelease.CanonRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g f p d k : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A B : Basis m n} {t : Fin m → ℚ}
    {s u v z : Memory} {W : Window}

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.Structured.Named.Op (lower)

structure Backup (s u : Memory) : Prop where
  seed : u 216 = s 21
  rows : u 217 = s 210
  source : u 218 = s 211
  grid : u 219 = s 212

theorem Backup.keep (h : Backup s u) (fr : ∀ i ∈ slots, v i = u i) : Backup s v :=
  ⟨(fr 216 (by decide)).trans h.seed, (fr 217 (by decide)).trans h.rows,
    (fr 218 (by decide)).trans h.source, (fr 219 (by decide)).trans h.grid⟩

theorem save_exact (cap : 256 < W.hi) (zero : u 255 = 0)
    (same : ∀ i ∈ saved, u i = s i) (wide : ∀ i ∈ saved, bits (s i) ≤ (W.env 0).width) :
    ∃ v, ExactRun W (block saveOps) u v 4 slots ∧ Backup s v := by
  have fit (i : ℕ) (hi : i ∈ saved) : bits (u i) ≤ (W.env 0).width := by
    rw [same i hi]
    exact wide i hi
  have safe : safeBlock W saveOps u := by
    simp [saveOps, safeBlock, safeOp, lower, instruction, operands, memoryAddresses, zero,
      eval, Finsupp.update_apply, fit 21 (by decide), fit 210 (by decide), fit 211 (by decide),
      fit 212 (by decide)]
    omega
  have wr : writesIn slots saveOps u := by simp [slots, saveOps, writesIn, lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock saveOps safe wr, ?_⟩
  constructor <;> simp [saveOps, evalBlock, lower, eval, Finsupp.update_apply, zero,
    same 21 (by decide), same 210 (by decide), same 211 (by decide), same 212 (by decide)]

theorem restore_exact (cap : 256 < W.hi) (zero : u 255 = 0)
    (h : Backup s u) (wide : ∀ i ∈ saved, bits (s i) ≤ (W.env 0).width) :
    ∃ v, ExactRun W (block restoreOps) u v 4 saved ∧ ∀ i ∈ saved, v i = s i := by
  have safe : safeBlock W restoreOps u := by
    simp [restoreOps, safeBlock, safeOp, lower, instruction, operands, memoryAddresses, zero,
      eval, Finsupp.update_apply, h.seed, h.rows, h.source, h.grid, wide 21 (by decide),
      wide 210 (by decide), wide 211 (by decide), wide 212 (by decide)]
    omega
  have wr : writesIn saved restoreOps u := by
    simp [saved, restoreOps, writesIn, lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock restoreOps safe wr, ?_⟩
  intro i hi
  simp only [saved, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp [restoreOps, evalBlock, lower, eval, Finsupp.update_apply, zero, h.seed, h.rows,
      h.source, h.grid]

def argRegs : Finset ℕ := {210,211,212}

theorem args_exact (high : 257 < f) (rows : s 230 = (m : ℤ)) (base : s 239 = (f : ℤ))
    (area : s 205 = ((m*n : ℕ) : ℤ)) (two : s 206 = 2)
    (vec : s 202 = ((f+QueryRAM.count m n : ℕ) : ℤ)) :
    ∃ u, ExactRun (window f m n w) (block argsOps) s u 4 argRegs ∧
      DenomRAM.Args (f+2) (score f m n) (m*n+m) u := by
  let W := window f m n w
  have cap := room f m n w
  change _ = W.hi at cap
  have wm : addressBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have wf : addressBits f ≤ (W.env 0).width := address_word (i := f) (by omega)
  have w2 : bits (2 : ℤ) ≤ (W.env 0).width := address_word (i := 2) (by omega)
  have prod : bits ((m : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have twice : bits ((m : ℤ)+m) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have ptr : bits ((f : ℤ)+QueryRAM.count m n) ≤ (W.env 0).width := by
    rw [← Nat.cast_add, QueryRAM.count]
    exact address_word (by omega)
  have safe : safeBlock W argsOps s := by
    simp [argsOps, safeBlock, safeOp, lower, instruction, operands, memoryAddresses, eval,
      Finsupp.update_apply, rows, base, area, two, vec, wm, wf, w2, prod, twice, ptr]
    omega
  have wr : writesIn argRegs argsOps s := by simp [argRegs, argsOps, writesIn, lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock argsOps safe wr, ?_⟩
  constructor <;> simp [argsOps, evalBlock, lower, eval, Finsupp.update_apply,
    rows, base, area, two, vec, score, count_eq]
  omega

/-- All four pointers are actual outputs. In either placement the first
target is selected by using one of 222 and 223. -/
structure Pointers (f m n : ℕ) (u : Memory) : Prop where
  matrix : u 221 = (score f m n : ℤ)
  rhs : u 222 = (target f m n : ℤ)
  zero : u 223 = (zeros f m n : ℤ)
  next : u 224 = (nextFree f m n : ℤ)

theorem out_exact (high : 257 < f) (rows : s 230 = (m : ℤ))
    (area : s 205 = ((m*n : ℕ) : ℤ)) (zero : s 255 = 0)
    (dst : s 212 = (score f m n : ℤ)) :
    ∃ u, ExactRun (window f m n w) (block outOps) s u 4 outputs ∧ Pointers f m n u := by
  let W := window f m n w
  have cap := room f m n w
  change _ = W.hi at cap
  have off := score_eq f m n
  have wm : addressBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have wd : addressBits (score f m n) ≤ (W.env 0).width :=
    address_word (i := score f m n) (by omega)
  have prod : bits ((m : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have tptr : bits ((score f m n : ℤ)+(m : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by omega)
  have zptr : bits ((score f m n : ℤ)+(m : ℤ)*n+m) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
    exact address_word (by omega)
  have safe : safeBlock W outOps s := by
    simp [outOps, safeBlock, safeOp, lower, instruction, operands, memoryAddresses, eval,
      Finsupp.update_apply, rows, area, zero, dst, wm, wd, prod, tptr, zptr]
    omega
  have wr : writesIn outputs outOps s := by simp [outputs, outOps, writesIn, lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock outOps safe wr, ?_⟩
  constructor <;> simp [outOps, evalBlock, lower, eval, Finsupp.update_apply,
    rows, area, zero, dst, nextFree, zeros, target]

#print axioms save_exact
#print axioms args_exact
#print axioms out_exact
#print axioms restore_exact

end CVPRelease.CanonRows
