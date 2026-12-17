import ExactCVP.ReleaseWarmClearPacked

/-!
# Optional continuation to the two physical Gram caches

This continuation has its own cost. It runs after the clearing breakpoint
and reuses the same residual array for both calls. The destination caches
are separate. Registers 235–241 survive the library calls. In particular
the old allocator cursor is saved before the Gram loop can overwrite 213.
-/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

namespace Caches

def leftCache (f m n : ℕ) := limit f m n + (m*n+m)
def rightCache (f m n : ℕ) := leftCache f m n + CacheRAM.cells n
def finish (f m n : ℕ) := rightCache f m n + CacheRAM.cells n

def lengths : Ops :=
  [.const r[235] 1, .mul r[236] r[213] r[235], .mul r[237] r[209] r[201],
   .add r[237] r[237] r[209], .sub r[238] r[236] r[235]]

def locate : Ops :=
  [.add r[239] r[237] r[237], .add r[239] r[239] r[239], .add r[239] r[239] r[235],
   .sub r[239] r[238] r[239], .add r[240] r[236] r[237]]

def selectOps (r : Fin 256) : Ops :=
  [.mul r[210] r[209] r[235], .mul r[211] r[236] r[235], .sub r[212] r r[237],
   .mul r[216] r[201] r[235], .mul r[230] r[240] r[235], .load r[231] r]

def nextOps : Ops :=
  [.mul r[241] r[201] r[201], .add r[241] r[241] r[201], .add r[241] r[241] r[201],
   .add r[241] r[241] r[201], .add r[241] r[241] r[235], .add r[240] r[240] r[241]]

def exitOps : Ops := [.add r[213] r[240] r[241]]

def beginText : Text := .seq (block lengths) (block locate)
def call (r : Fin 256) : Text := .seq (block (selectOps r)) CacheRAM.fullText
def both : Text := .seq beginText (.seq (call r[239])
  (.seq (block nextOps) (.seq (call r[238]) (block exitOps))))

def callTicks (m n : ℕ) := 6 + CacheRAM.fullTicks m n
def bothTicks (m n : ℕ) := 10 + (callTicks m n + (6 + (callTicks m n + 1)))

theorem both_size : (lowered both).size = 355 := rfl
theorem both_clean : coinFree (lowered both) = true := rfl

theorem both_rate (m n : ℕ) :
    bothTicks m n = 16*((n+1)*m) + n*(n+1)*(23*m+17) + 2*n*(10*m+24) +
      2*(n*n*(10*m+13) + n*(10*m+25)) + 95 := by
  have rate := CacheRAM.full_rate m n
  unfold bothTicks callTicks
  omega

def held := rg 235 7
def selectRegs : Finset ℕ := {210,211,212,216,230,231}
def callWrites (p a m n : ℕ) := selectRegs ∪ CacheRAM.fullWrites p a m n
def bothWrites (f m n : ℕ) :=
  held ∪ {213} ∪ callWrites (limit f m n) (leftCache f m n) m n ∪
    callWrites (limit f m n) (rightCache f m n) m n

theorem mem_call {i p a m n : ℕ} : i ∈ callWrites p a m n ↔
    (20 ≤ i ∧ i < 28) ∨ (30 ≤ i ∧ i ≤ 40) ∨ (210 ≤ i ∧ i ≤ 216) ∨ i = 220 ∨
    (224 ≤ i ∧ i ≤ 228) ∨ i = 230 ∨ i = 231 ∨ i = 256 ∨
    (p ≤ i ∧ i < p+(n+1)*m) ∨ (a ≤ i ∧ i < a+CacheRAM.cells n) := by
  simp only [callWrites, selectRegs, CacheRAM.fullWrites, CacheRAM.prepareWrites,
    CacheRAM.savedRegs, CacheRAM.restoredRegs, GramRAM.fullWrites, GramRAM.stageWrites,
    CacheRAM.writes, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg,
    CacheRAM.mem_bank, GramRAM.mem_stageLocal]
  omega

theorem count_eq (m n : ℕ) : (n+1)*m = m*n+m := by rw [Nat.succ_mul, Nat.mul_comm n m]

theorem mem_both {i f m n : ℕ} : i ∈ bothWrites f m n ↔
    (20 ≤ i ∧ i < 28) ∨ (30 ≤ i ∧ i ≤ 40) ∨ (210 ≤ i ∧ i ≤ 216) ∨ i = 220 ∨
    (224 ≤ i ∧ i ≤ 228) ∨ i = 230 ∨ i = 231 ∨ (235 ≤ i ∧ i < 242) ∨ i = 256 ∨
    (limit f m n ≤ i ∧ i < finish f m n) := by
  simp only [bothWrites, held, Finset.mem_union, Finset.mem_singleton, mem_rg, mem_call,
    count_eq, finish, rightCache, leftCache]
  omega

def mag (m n b : ℕ) := DenomRAM.workBits (m*n+m) (WarmTargets.width n b)
def cacheWindow (f m n b : ℕ) : Window :=
  ⟨258, finish f m n, 3*GramActual.field m n (mag m n b), by decide⟩

theorem mag_fits (f m n b : ℕ) : mag m n b ≤ ((cacheWindow f m n b).env 0).width := by
  simp only [cacheWindow, Window.env, GramActual.field]
  omega

variable {s u : Memory} {f m n b : ℕ}

structure Saved (f m n : ℕ) (s : Memory) : Prop where
  height : s 209 = (m : ℤ)
  cols : s 201 = (n : ℤ)
  one : s 235 = 1
  start : s 236 = (limit f m n : ℤ)
  length : s 237 = ((m*n+m : ℕ) : ℤ)
  right : s 238 = (scaleAt (rightBase f m n) m n : ℤ)

theorem shape (f m n : ℕ) :
    scaleAt (leftBase f n) m n + (4*(m*n+m)+1) = scaleAt (rightBase f m n) m n := by
  unfold rightBase afterSide scaleAt gramBase scoreBase
  omega

theorem lengths_exact (low : 257 < f) (b : ℕ)
    (height : s 209 = (m : ℤ)) (cols : s 201 = (n : ℤ))
    (cursor : s 213 = (limit f m n : ℤ)) :
    ∃ u, ExactRun (cacheWindow f m n b) (block lengths) s u 5 held ∧ Saved f m n u := by
  let W := cacheWindow f m n b
  have top : limit f m n + (m*n+m) ≤ W.hi :=
    (Nat.le_add_right (leftCache f m n) (CacheRAM.cells n)).trans (Nat.le_add_right ..)
  have start := limit_eq f m n
  have wm : addressBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word (i := n) (by omega)
  have wl : addressBits (limit f m n) ≤ (W.env 0).width := address_word (i := limit f m n) (by omega)
  have wmn : bits ((m : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have safe : safeBlock W lengths s := by
    simp [lengths, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, cursor, height, cols, wm, wn, wl, wmn,
      WarmTargets.one_width]
    omega
  have wr : writesIn held lengths s := by
    simp [lengths, writesIn, Named.Op.lower, writeAddress, held, mem_rg]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  constructor <;> simp [lengths, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    height, cols, cursor, limit, afterSide]

theorem locate_exact (low : 257 < f) (b : ℕ) (h : Saved f m n s) :
    ∃ u, ExactRun (cacheWindow f m n b) (block locate) s u 5 held ∧
      Saved f m n u ∧ u 239 = (scaleAt (leftBase f n) m n : ℤ) ∧
      u 240 = (leftCache f m n : ℤ) := by
  let W := cacheWindow f m n b
  have top : limit f m n + (m*n+m) ≤ W.hi :=
    (Nat.le_add_right (leftCache f m n) (CacheRAM.cells n)).trans (Nat.le_add_right ..)
  have endp : limit f m n = scaleAt (rightBase f m n) m n + 1 := rfl
  have eq := shape f m n
  have high := limit_eq f m n
  have wp : bits (s 236) ≤ (W.env 0).width := by rw [h.start]; exact address_word (by omega)
  have wd : bits (s 238) ≤ (W.env 0).width := by rw [h.right]; exact address_word (by omega)
  have wl : bits (s 237) ≤ (W.env 0).width := by rw [h.length]; exact address_word (by omega)
  have w₂ : bits (s 237 + s 237) ≤ (W.env 0).width := by
    rw [h.length, ← Nat.cast_add]; exact address_word (by omega)
  have w₄ : bits (s 237 + s 237 + (s 237 + s 237)) ≤ (W.env 0).width := by
    rw [h.length, ← Nat.cast_add, ← Nat.cast_add]; exact address_word (by omega)
  have w₅ : bits (s 237 + s 237 + (s 237 + s 237) + 1) ≤ (W.env 0).width := by
    rw [h.length, ← Nat.cast_add, ← Nat.cast_add, ← Int.natCast_succ]
    exact address_word (by omega)
  have safe : safeBlock W locate s := by
    simp [locate, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.one, wp, wd, wl, w₂, w₄, w₅, WarmTargets.one_width]
    omega
  have wr : writesIn held locate s := by
    simp [locate, writesIn, Named.Op.lower, writeAddress, held, mem_rg]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp [locate, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, leftCache,
      h.one, h.start, h.height, h.cols, h.right, h.length]
  omega

#print axioms both
#print axioms both_rate
#print axioms cacheWindow
#print axioms locate_exact

end Caches
end CVPRelease.WarmClear
