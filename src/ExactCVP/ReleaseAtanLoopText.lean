import ExactCVP.ReleaseSeries
import ExactCVP.Base

/-!
# Fixed RAM text for the unreduced arctangent recurrence

The counter in 25 counts *remaining* terms. Registers 26–29 hold the square
of the argument and the literals 0, 1, 2. Registers 30 and 31 are overwritten
before their first read in each iteration. Registers 47 and 48 lie outside the
entire pass, including initialization and loop control.
-/

namespace CVPRelease.AtanLoop

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Series

/-- Physical representation, in field order. -/
def FieldsAt (m : Memory) (a : Atan) : Prop :=
  m 20 = a.num ∧ m 21 = a.den ∧ m 22 = a.power ∧ m 23 = a.odd ∧ m 24 = a.sign

/-- Physical result of the two-pass evaluation. -/
def PairAt (m : Memory) (p : ℤ × ℤ) : Prop := m 20 = p.1 ∧ m 21 = p.2

/-- Neither parameter register is in the write set of the generic pass. -/
def passRegs : Finset ℕ := insert ctl (rg 20 12)

/-- Only the wrapper adds writes to 47, 48, 200, 201. Register 202 is read-only. -/
def piRegs : Finset ℕ := passRegs ∪ rg 47 2 ∪ rg 200 2

theorem mem_passRegs {i : ℕ} : i ∈ passRegs ↔ i = 256 ∨ 20 ≤ i ∧ i < 32 := by
  rw [passRegs, Finset.mem_insert, mem_rg]
  rfl

theorem mem_piRegs {i : ℕ} :
    i ∈ piRegs ↔ (i = 256 ∨ 20 ≤ i ∧ i < 32) ∨ (47 ≤ i ∧ i < 49) ∨ (200 ≤ i ∧ i < 202) := by
  rw [piRegs, Finset.mem_union, Finset.mem_union, mem_passRegs, mem_rg, mem_rg, or_assoc]

theorem passRegs_subset : passRegs ⊆ piRegs :=
  Finset.subset_union_left.trans Finset.subset_union_left

theorem piRegs_bound {i : ℕ} (h : i ∈ piRegs) :
    i = ctl ∨ (20 ≤ i ∧ i < 50) ∨ i = 200 ∨ i = 201 := by
  rw [mem_piRegs] at h
  change i = 256 ∨ _
  omega

/-- A dirty bank is allowed on entry. Only 200 and 201 are read from it. -/
def initOps : Ops :=
  [.const r[20] 0, .const r[21] 1, .add r[22] r[200] r[20],
   .const r[23] 1, .const r[24] 1, .add r[25] r[201] r[20],
   .mul r[26] r[200] r[200], .const r[27] 0, .const r[28] 1, .const r[29] 2]

/-- Compute the common factor and signed old denominator before mutating
either. The old power is used in the factor, then advanced by the square. -/
def stepOps : Ops :=
  [.mul r[30] r[23] r[22], .mul r[31] r[24] r[21],
   .mul r[20] r[20] r[30], .add r[20] r[20] r[31], .mul r[21] r[21] r[30],
   .mul r[22] r[22] r[26], .add r[23] r[23] r[29], .sub r[24] r[27] r[24],
   .sub r[25] r[25] r[28]]

/-- Fixed pass for any signed argument in 200 and natural count in 201. -/
def atanText : Text := .seq (block initOps) (.whilePos r[25] (block stepOps))

/-- Form the first count by adding one and doubling. -/
def firstOps : Ops :=
  [.const r[200] 5, .const r[201] 1, .add r[201] r[202] r[201], .add r[201] r[201] r[201]]

/-- Save both unreduced words, increment the retained count and replace the base. -/
def secondOps : Ops :=
  [.const r[26] 0, .add r[47] r[20] r[26], .add r[48] r[21] r[26],
   .const r[26] 1, .add r[201] r[201] r[26], .const r[200] 239]

/-- Compute both scaled cross-products before overwriting the second pair. -/
def combineOps : Ops :=
  [.const r[30] 16, .mul r[30] r[30] r[47], .mul r[30] r[30] r[21],
   .const r[31] 4, .mul r[31] r[31] r[20], .mul r[31] r[31] r[48],
   .sub r[20] r[30] r[31], .mul r[21] r[48] r[21]]

/-- The only external input to the Machin evaluation is the index in 202. -/
def piText : Text :=
  .seq (block firstOps) (.seq atanText (.seq (block secondOps) (.seq atanText (block combineOps))))

def atanTicks (k : ℕ) : ℕ := 12 * k + 13
def piTicks (j : ℕ) : ℕ := 48 * j + 104

theorem atanText_clean : coinFree (lowered atanText) = true := rfl
theorem piText_clean : coinFree (lowered piText) = true := rfl

theorem atanText_size : (lowered atanText).size = 24 := rfl
theorem piText_size : (lowered piText).size = 66 := rfl

theorem atanTicks_linear (k : ℕ) : atanTicks k ≤ 13 * (k + 1) := by
  unfold atanTicks
  omega

theorem piTicks_linear (j : ℕ) : piTicks j ≤ 104 * (j + 1) := by
  unfold piTicks
  omega

end CVPRelease.AtanLoop
