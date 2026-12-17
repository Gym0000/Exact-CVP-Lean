import ExactCVP.ReleaseWeighted

/-!
# One shared suffix table

The immutable header in 230 through 235 contains the ambient dimension, row
stride, matrix base, child count, common scale and precision. Words 217 and 218
hold the numerator and denominator of the variance. All other low words may be
dirty. The three input arrays are contiguous, followed by four output arrays.
-/

namespace CVPRelease.WeightJoin

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open WeighAll (Fraction)
open Spec (Basis Coeff)

/-- The target follows the row-major cleared matrix. -/
def targetBase (p m h : ℕ) := p + m*h

/-- There are N consecutive rows of stride h at this address. -/
def rowBase (p m h : ℕ) := targetBase p m h + m

/-- First writable high word. -/
def scoreBase (p m h N : ℕ) := rowBase p m h + N*h

/-- All subsequent addresses are relative to the score base o. -/
def pairs (o N : ℕ) := o + N
def weights (o N : ℕ) := pairs o N + 2*N
def sums (o N : ℕ) := weights o N + N
def limit (o N : ℕ) := sums o N + N

theorem limit_eq (p m h N : ℕ) :
    limit (scoreBase p m h N) N = p + m*h + m + N*h + 5*N := by
  unfold limit sums weights pairs scoreBase rowBase targetBase
  omega

/-- Compute the scoring ABI and retain the physical row pointer in 224. -/
def setup : Text := block [
  .const r[25] 1,
  .mul r[210] r[230] r[25], .mul r[211] r[231] r[25], .mul r[212] r[232] r[25],
  .mul r[213] r[230] r[231], .add r[213] r[212] r[213],
  .add r[224] r[213] r[230], .mul r[214] r[224] r[25],
  .mul r[215] r[233] r[25], .mul r[216] r[233] r[231], .add r[216] r[224] r[216]]

/-- Square the original scale once and install the weighting registers.
Register 216 still contains the start of the numerator array. -/
def install : Text := block [
  .const r[25] 1, .mul r[26] r[234] r[234], .mul r[30] r[233] r[25],
  .mul r[210] r[235] r[25], .add r[220] r[216] r[233], .mul r[221] r[233] r[25],
  .add r[222] r[233] r[233], .add r[222] r[220] r[222], .add r[223] r[222] r[233]]

/-- Decrement first, then form all three effective addresses for the same ID. -/
def locate : Text := block [
  .sub r[30] r[30] r[25], .add r[27] r[216] r[30],
  .add r[28] r[30] r[30], .add r[28] r[220] r[28], .add r[29] r[28] r[25]]

def transferPair : Text := .seq (.atom (.load r[20] r[27]))
  (.seq (.atom (.store r[28] r[20])) (.atom (.store r[29] r[26])))

/-- Descending traversal preserves the original order in the packed array. -/
def packLoop : Text := .whilePos r[30] (.seq locate transferPair)

def packText : Text := .seq install packLoop

def prepare : Text := .seq setup ScoreRAM.tableText

def text : Text := .seq prepare (.seq packText WeighAll.fullText)

def program (pc : ℕ) : LinftySVP.Algorithm.Program := fragment ctl (lowered text) pc

theorem clean : coinFree (lowered text) = true :=
  coinFree_seq (coinFree_seq (by rfl) ScoreRAM.table_clean)
    (coinFree_seq (by rfl) WeighAll.full_clean)

theorem text_size : (lowered text).size = 261 := rfl

def setupWrites : Finset ℕ := {25, 224} ∪ rg 210 7
def installWrites : Finset ℕ := {25, 26, 30, 210} ∪ rg 220 4
def locateWrites : Finset ℕ := rg 27 4
def loopWrites (o N : ℕ) : Finset ℕ := {20, 256} ∪ locateWrites ∪ rg (pairs o N) (2*N)
def packWrites (o N : ℕ) := installWrites ∪ loopWrites o N
def prepareWrites (o N : ℕ) := setupWrites ∪ ScoreRAM.tableWrites o N
def writes (o N : ℕ) :=
  prepareWrites o N ∪ (packWrites o N ∪ WeighAll.fullWrites (weights o N) (sums o N) N)

theorem mem_setupWrites {a : ℕ} :
    a ∈ setupWrites ↔ a = 25 ∨ a = 224 ∨ 210 ≤ a ∧ a < 217 := by
  simp only [setupWrites, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, mem_rg,
    or_assoc]

theorem mem_installWrites {a : ℕ} : a ∈ installWrites ↔
    a = 25 ∨ a = 26 ∨ a = 30 ∨ a = 210 ∨ 220 ≤ a ∧ a < 224 := by
  simp only [installWrites, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, mem_rg,
    or_assoc]

theorem mem_loopWrites {a o N : ℕ} : a ∈ loopWrites o N ↔
    a = 20 ∨ a = 256 ∨ (27 ≤ a ∧ a < 31) ∨ (pairs o N ≤ a ∧ a < weights o N) := by
  simp only [loopWrites, locateWrites, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_union, mem_rg, or_assoc, weights]

theorem mem_prepareWrites {a o N : ℕ} : a ∈ prepareWrites o N ↔
    (20 ≤ a ∧ a < 32) ∨ a = 202 ∨ (210 ≤ a ∧ a < 217) ∨ a = 220 ∨
      a = 224 ∨ a = 256 ∨ (o ≤ a ∧ a < o+N) := by
  rw [prepareWrites, Finset.mem_union, mem_setupWrites, ScoreRAM.mem_tableWrites]
  omega

/-- Exactly four consecutive writable high ranges, with no writable padding. -/
theorem mem_writes {a o N : ℕ} : a ∈ writes o N ↔
    (20 ≤ a ∧ a < 37) ∨ (47 ≤ a ∧ a < 49) ∨ (200 ≤ a ∧ a < 204) ∨
    (210 ≤ a ∧ a < 217) ∨ (220 ≤ a ∧ a < 225) ∨ a = 256 ∨
    (o ≤ a ∧ a < limit o N) := by
  simp only [writes, Finset.mem_union, mem_prepareWrites, packWrites, mem_installWrites,
    mem_loopWrites, WeighAll.fullWrites, WeighAll.mem_writes, mem_rg, limit, sums, weights, pairs]
  omega

def packTicks (N : ℕ) := 9 + (N*((5+3)+3) + 3)

def ticks (m h N b : ℕ) :=
  (11 + ScoreRAM.tableTicks N m h) + (packTicks N + WeighAll.fullTicks N b)

theorem ticks_eq (m h N b : ℕ) :
    ticks m h N b = N * (m*(10*h+17) + 201*b + 596) + 53 := by
  rw [ticks, (ScoreRAM.table_rate N m h).1]
  unfold packTicks WeighAll.fullTicks
  ring

/-- The raw denominator needs at most twice the bit length of the common scale. -/
def pairWidth (w m h e : ℕ) := max (ScoreRAM.scoreWidth w m h) (2*e)

def width (w m h e f b : ℕ) := WeighAll.width (pairWidth w m h e) f b

def window (o N w m h e f b : ℕ) :=
  WeighAll.window (limit o N) (pairWidth w m h e) f b

#print axioms setup
#print axioms install
#print axioms locate
#print axioms transferPair
#print axioms packLoop
#print axioms packText
#print axioms prepare
#print axioms text
#print axioms program
#print axioms limit_eq
#print axioms mem_setupWrites
#print axioms mem_installWrites
#print axioms mem_loopWrites
#print axioms mem_prepareWrites
#print axioms mem_writes
#print axioms ticks_eq
end CVPRelease.WeightJoin
