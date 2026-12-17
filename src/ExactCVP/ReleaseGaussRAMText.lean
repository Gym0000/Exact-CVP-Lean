import ExactCVP.ReleaseSeriesCoin
import ExactCVP.ReleaseExpLoop
import ExactCVP.ReleaseAtanLoop
import RSA.RAM.Lib.Build.Trace

/-!
# Fixed text for the dyadic exponential coin

The guarded path first produces the Machin precision in 202, then consumes
the two physical outputs of the Machin code. The countdown in 26 doubles
the scale in 203 before the exponential code reuses 25 and 26. There are
no indirect accesses, external tables or random instructions.
-/

namespace CVPRelease.GaussRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Series
open RSA.Machine.Primitives

/-- Only these three cells are read before being initialized. -/
structure Inputs (m : Memory) (h : ℕ) (x y : ℤ) : Prop where
  precision : m 210 = (h : ℤ)
  numerator : m 211 = x
  denominator : m 212 = y

/-- The output, Machin scratch, four exponential parameters and control cell. -/
def writes : Finset ℕ := AtanLoop.piRegs ∪ rg 202 2

@[simp] theorem mem_writes {i : ℕ} :
    i ∈ writes ↔ i = 256 ∨ (20 ≤ i ∧ i < 32) ∨ (47 ≤ i ∧ i < 49) ∨ (200 ≤ i ∧ i < 204) := by
  rw [writes, Finset.mem_union, AtanLoop.mem_piRegs, mem_rg]
  omega

theorem pi_subset : AtanLoop.piRegs ⊆ writes := Finset.subset_union_left

theorem exp_subset : ExpLoop.writes ⊆ writes := by
  intro i hi
  rw [ExpLoop.mem_writes] at hi
  rw [mem_writes]
  omega

theorem control_mem : ctl ∈ writes := mem_writes.mpr (.inl rfl)

theorem Inputs.frame {m n : Memory} {h : ℕ} {x y : ℤ}
    (a : Inputs m h x y) (fr : SameOutside writes m n) : Inputs n h x y :=
  ⟨(fr 210 (by simp)).trans a.precision, (fr 211 (by simp)).trans a.numerator,
    (fr 212 (by simp)).trans a.denominator⟩

/-- The signed difference is positive exactly when the series is needed. -/
def testOps : Ops :=
  [.mul r[20] r[210] r[212], .sub r[20] r[20] r[211]]

def zeroText : Text := block [.const r[20] 0]

def precisionOps : Ops :=
  [.add r[202] r[210] r[210], .const r[20] 6, .add r[202] r[202] r[20]]

/-- Save the scaled fraction, set both counts and initialize the scale to one. -/
def setupOps : Ops :=
  [.mul r[200] r[211] r[20], .mul r[201] r[212] r[21],
   .const r[25] 1, .add r[26] r[210] r[25], .const r[202] 10,
   .mul r[202] r[202] r[26], .const r[203] 1]

def doubleOps : Ops :=
  [.add r[203] r[203] r[203], .sub r[26] r[26] r[25]]

def doubleText : Text := .whilePos r[26] (block doubleOps)

def prepareText : Text := .seq (block setupOps) doubleText

def activeText : Text :=
  .seq (block precisionOps) (.seq AtanLoop.piText (.seq prepareText ExpLoop.text))

/-- The entire coin routine. The program has no parameters. -/
def text : Text := .seq (block testOps) (.ifPos r[20] activeText zeroText)

theorem text_clean : coinFree (lowered text) = true := rfl
theorem text_size : (lowered text).size = 111 := rfl

/-- One positive test, two arithmetic instructions and two back-edge
instructions per doubling, followed by a failed test and exit transfer. -/
def doubleTicks (h : ℕ) : ℕ := (h+1) * (2+3) + 3

def activeTicks (h : ℕ) : ℕ :=
  3 + (AtanLoop.piTicks (precision h) + ((7 + doubleTicks h) + ExpLoop.ticks (terms h)))

/-- Includes the multiplication, subtraction and branch before the active path. -/
def ticks (h : ℕ) : ℕ := 201 * h + 526

theorem ticks_eq (h : ℕ) : ticks h = 2 + (1 + activeTicks h) := by
  unfold ticks activeTicks AtanLoop.piTicks precision doubleTicks ExpLoop.ticks terms
  omega

theorem ticks_linear (h : ℕ) : ticks h ≤ 526 * (h+1) := by unfold ticks; omega

end CVPRelease.GaussRAM
