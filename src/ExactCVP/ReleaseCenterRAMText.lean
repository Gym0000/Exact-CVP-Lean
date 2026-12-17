import ExactCVP.ReleaseCenterBits
import ExactCVP.ReleaseScalarLoop
import RSA.RAM.Lib.Scalar.Normalize

/-!
# A two-pass affine row in the fixed bank

The countdown before a successful test is j+1. Doubling it gives the
offset of the numerator of coefficient j. All indirect loads are followed
by an instruction consuming the loaded field, including the first load
of the offset denominator. The latter copy is an identity.
-/

namespace CVPRelease.CenterRAM

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open CVPBase.Distance (clear)

/-- 21 holds the product, 22 the countdown, 23 one and 28 zero. -/
def beginOps : Ops :=
  [.const r[23] 1, .const r[28] 0, .add r[22] r[248] r[28],
   .add r[24] r[249] r[23], .load r[21] r[24], .add r[21] r[21] r[28]]

def indexOps : Ops :=
  [.add r[24] r[22] r[22], .add r[24] r[249] r[24], .add r[24] r[24] r[23]]

def factorOps : Ops :=
  [.load r[25] r[24], .mul r[21] r[21] r[25], .sub r[22] r[22] r[23]]

def denBody : Text := .seq (block indexOps) (block factorOps)
def denLoop : Text := .whilePos r[22] denBody

def resetOps : Ops := [.const r[20] 0, .add r[22] r[248] r[20]]

/-- Clear one coefficient at the product denominator in register 21. -/
def clearOps : Ops :=
  [.load r[25] r[24], .ediv r[25] r[21] r[25], .sub r[24] r[24] r[23],
   .load r[26] r[24], .mul r[26] r[26] r[25]]

def termOps : Ops :=
  [.sub r[22] r[22] r[23], .add r[24] r[250] r[22],
   .load r[27] r[24], .mul r[27] r[27] r[26], .add r[20] r[27] r[20]]

def numBody : Text := .seq (block indexOps) (.seq (block clearOps) (block termOps))
def numLoop : Text := .whilePos r[22] numBody

/-- Subtract the accumulated correction from the cleared offset. -/
def subtractOps : Ops :=
  [.add r[24] r[249] r[23], .load r[25] r[24], .ediv r[25] r[21] r[25],
   .load r[26] r[249], .mul r[26] r[26] r[25], .sub r[20] r[26] r[20]]

def rawText : Text := .seq (.seq (block beginOps) denLoop)
  (.seq (.seq (block resetOps) numLoop) (block subtractOps))

/-- Explicit finite bank indices keep the text independent of casting proofs. -/
def orient : Text := .ifPos r[21] .skip
  (.seq (block [.const r[22] 0, .sub r[23] r[22] r[21]])
    (.ifPos r[23] (block [.sub r[20] r[22] r[20], .sub r[21] r[22] r[21]])
      (block [.const r[20] 0, .const r[21] 1])))

def normalize : Text := .seq orient (.seq RSA.RAM.Lib.Scalar.gcdSeed
  (.seq RSA.RAM.Lib.Scalar.gcdLoop (block RSA.RAM.Lib.Scalar.normDivide)))

theorem normalize_eq : normalize = RSA.RAM.Lib.Scalar.normCore := rfl

def returnOps : Ops :=
  [.const r[28] 0, .add r[222] r[20] r[28], .add r[223] r[21] r[28]]

/-- The whole center call, with the scalar sampler's two canonical output words. -/
def text : Text := .seq rawText (.seq normalize (block returnOps))

theorem text_clean : coinFree (lowered text) = true := rfl
theorem text_size : (lowered text).size = 76 := rfl
theorem normalize_size : (lowered normalize).size = 30 := rfl

def scanWrites : Finset ℕ := rg 20 9 ∪ {256}
def writes : Finset ℕ := scanWrites ∪ {30, 33, 36, 37, 40, 222, 223}

theorem mem_scan {i : ℕ} : i ∈ scanWrites ↔ 20 ≤ i ∧ i ≤ 28 ∨ i = 256 := by
  simp only [scanWrites, Finset.mem_union, mem_rg, Finset.mem_singleton]
  omega

theorem mem_writes {i : ℕ} : i ∈ writes ↔ 20 ≤ i ∧ i ≤ 28 ∨ i = 256 ∨ i = 30 ∨
    i = 33 ∨ i = 36 ∨ i = 37 ∨ i = 40 ∨ i = 222 ∨ i = 223 := by
  simp only [writes, Finset.mem_union, mem_scan, Finset.mem_insert, Finset.mem_singleton, or_assoc]

theorem writes_allowed :
    writes ⊆ rg 20 80 ∪ rg 200 20 ∪ {222, 223} ∪ rg 226 14 ∪ {256} := by
  intro i hi
  rw [mem_writes] at hi
  simp only [Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem writes_card : writes.card = 17 := by decide

def width (n H Y : ℕ) := Y + dotGrowth n H
def rawTicks (n : ℕ) := (6 + (n*(6+3)+3)) + ((2 + (n*(13+3)+3)) + 6)
def ticks (n H Y : ℕ) := rawTicks n + ((22 + 12 * width n H Y) + 3)

theorem ticks_eq (n H Y : ℕ) :
    ticks n H Y = 25*n + 12*(Y + H + (n+1)*H + n + 1) + 45 := by
  unfold ticks rawTicks width dotGrowth
  omega

#print axioms RSA.RAM.Lib.Scalar.normCore
#print axioms normalize
#print axioms text
#print axioms width
#print axioms ticks
#print axioms ScalarLoop.text
#print axioms RSA.RAM.Lib.Scalar.normCore_run

end CVPRelease.CenterRAM

