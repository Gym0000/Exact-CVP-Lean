import ExactCVP.ReleaseSeries
import ExactCVP.Base

/-!
# Fixed text and register interface for the exponential sum

Registers 200 through 203 are read only. The sum occupies 21 through 24.
Register 25 holds one. At loop heads, 26 contains the number of terms
remaining. Inside the body it holds the common multiplier and at return
it holds the divisor. The rounding block alone touches 20.
-/

namespace CVPRelease.ExpLoop

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Series

/-- Initialize the four fields, the increment and the guard from scratch. -/
def initOps : Ops :=
  [.const r[21] 1, .const r[22] 1, .const r[23] 1, .const r[24] 0,
   .const r[25] 1, .sub r[26] r[202] r[24]]

/-- One unreduced update. The final subtraction restores the guard. -/
def stepOps : Ops :=
  [.add r[24] r[24] r[25], .mul r[26] r[201] r[24],
   .mul r[23] r[23] r[200], .mul r[21] r[21] r[26],
   .add r[21] r[21] r[23], .mul r[22] r[22] r[26],
   .sub r[26] r[202] r[24]]

/-- Read the supplied dyadic scale and round with one Euclidean division. -/
def roundOps : Ops :=
  [.mul r[20] r[203] r[22], .add r[20] r[20] r[21],
   .add r[26] r[21] r[21], .ediv r[20] r[20] r[26]]

def loopText : Text := .whilePos r[26] (block stepOps)
def sumText : Text := .seq (block initOps) loopText
def roundText : Text := block roundOps
def text : Text := .seq sumText roundText

theorem sumText_clean : coinFree (lowered sumText) = true := rfl
theorem roundText_clean : coinFree (lowered roundText) = true := rfl
theorem text_clean : coinFree (lowered text) = true := rfl

theorem sumText_size : (lowered sumText).size = 18 := rfl
theorem text_size : (lowered text).size = 22 := rfl

/-- The exact placed image. The backward jump reaches the test at offset 6.
The exit jumps to offset 18, so only the last instruction divides. -/
theorem text_image (pc : ℕ) : fragment ctl (lowered text) pc =
    [.const 21 1, .const 22 1, .const 23 1, .const 24 0, .const 25 1, .sub 26 202 24,
     .jmpPos 26 (pc+9), .const 256 1, .jmpPos 256 (pc+18),
     .add 24 24 25, .mul 26 201 24, .mul 23 23 200, .mul 21 21 26,
     .add 21 21 23, .mul 22 22 26, .sub 26 202 24,
     .const 256 1, .jmpPos 256 (pc+6),
     .mul 20 203 22, .add 20 20 21, .add 26 21 21, .ediv 20 20 26] := rfl

/-- Each positive test costs one instruction and each back edge costs two.
The last failed test and its exit transfer cost three. -/
def sumTicks (k : ℕ) := 10 * k + 9
def ticks (k : ℕ) := 10 * k + 13

theorem sumTicks_linear (k : ℕ) : sumTicks k ≤ 10 * (k + 1) := by unfold sumTicks; omega
theorem ticks_linear (k : ℕ) : ticks k ≤ 13 * (k + 1) := by unfold ticks; omega

def sumWrites : Finset ℕ := insert 256 (rg 21 6)
def writes : Finset ℕ := insert 256 (rg 20 7)

@[simp] theorem mem_sumWrites {i : ℕ} :
    i ∈ sumWrites ↔ i = 256 ∨ 21 ≤ i ∧ i < 27 := by simp [sumWrites]
@[simp] theorem mem_writes {i : ℕ} :
    i ∈ writes ↔ i = 256 ∨ 20 ≤ i ∧ i < 27 := by simp [writes]

theorem sumWrites_sub : sumWrites ⊆ writes := by
  intro i hi
  rw [mem_sumWrites] at hi
  rw [mem_writes]
  omega

theorem writes_sub : writes ⊆ insert 256 (rg 20 30) := by
  intro i hi
  rw [mem_writes] at hi
  simp only [Finset.mem_insert, mem_rg]
  omega

/-- Specification of the word supplied in register 203. -/
def scale (h : ℕ) : ℤ := Int.ofNat (Nat.pow 2 (h+1))

structure Inputs (m : Memory) (u v : ℤ) (k h : ℕ) : Prop where
  numerator : m 200 = u
  denominator : m 201 = v
  count : m 202 = (k : ℤ)
  dyadic : m 203 = scale h

structure InputBits (w : ℕ) (u v : ℤ) (k h : ℕ) : Prop where
  numerator : bits u ≤ w
  denominator : bits v ≤ w
  count : bits (k : ℤ) ≤ w
  dyadic : bits (scale h) ≤ w

structure Fields (m : Memory) (a : ExpSum) : Prop where
  num : m 21 = a.num
  den : m 22 = a.den
  power : m 23 = a.power
  index : m 24 = a.index

structure FieldBits (b : ℕ) (a : ExpSum) : Prop where
  num : bits a.num ≤ b
  den : bits a.den ≤ b
  power : bits a.power ≤ b
  index : bits a.index ≤ b

/-- The only external bound on the growing recurrence. -/
def SeriesBound (b : ℕ) (u v : ℤ) (k : ℕ) : Prop :=
  ∀ i ≤ k, FieldBits b (partialSum u v i)

theorem Inputs.frame {m n : Memory} {u v : ℤ} {k h : ℕ} (x : Inputs m u v k h)
    (fr : SameOutside writes m n) : Inputs n u v k h :=
  ⟨(fr 200 (by simp)).trans x.numerator, (fr 201 (by simp)).trans x.denominator,
   (fr 202 (by simp)).trans x.count, (fr 203 (by simp)).trans x.dyadic⟩

end CVPRelease.ExpLoop
