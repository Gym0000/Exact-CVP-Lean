import ExactCVP.ReleaseLevelFields
import ExactCVP.ReleaseCenterRAM
import ExactCVP.ReleaseGramCore
import RSA.RAM.Lib.Scalar.Normalize

/-!
# Integer cache to canonical rational row

The single row entry reads 210 through 215 as dimension, index, row pointer,
target pointer, matrix pointer and destination. The inner entry keeps its
private copies of the varying descriptors in 71, 72, 73 and 75. This also
lets the batch entry select rows without changing the caller's descriptors.
-/

namespace CVPRelease.ShearRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- Compute the row-major address for row 50 and column 62. The same code
is used for the diagonal and for the column scan. -/
def indexOps : Ops :=
  [.add r[51] r[72] r[50], .mul r[52] r[50] r[210],
   .add r[52] r[52] r[62], .add r[52] r[214] r[52]]

def productOps : Ops :=
  [.load r[53] r[51], .load r[54] r[52], .mul r[55] r[53] r[54]]

def productText : Text := .seq (block indexOps) (block productOps)

def dotInit : Ops := [.const r[20] 0, .add r[50] r[210] r[20]]
def decOps : Ops := [.sub r[50] r[50] r[64]]
def accOps : Ops := [.add r[20] r[55] r[20]]
def dotBody : Text := .seq (block decOps) (.seq productText (block accOps))
def dotText : Text := .seq (block dotInit) (.whilePos r[50] dotBody)

/-- The normalizer consumes 20 and 21. Its scratch does not include 60,
where the original divisor is kept across all calls. -/
def normalize : Text := .seq (block [.add r[21] r[60] r[65]]) CenterRAM.normalize

def zeroOps : Ops := [.const r[20] 0, .const r[21] 1]
def compareOps : Ops := [.sub r[56] r[62] r[71]]
def choose : Text := .ifPos r[56] (.seq dotText normalize) (block zeroOps)
def coefficient : Text := .seq (block compareOps) choose

/-- Store both canonical fields, leaving the cursor at the next numerator. -/
def putOps : Ops :=
  [.store r[61] r[20], .add r[61] r[61] r[64],
   .store r[61] r[21], .add r[61] r[61] r[64]]

def advanceOps : Ops := [.add r[62] r[62] r[64], .sub r[63] r[63] r[64]]
def columnBody : Text := .seq coefficient (.seq (block putOps) (block advanceOps))
def columns : Text := .whilePos r[63] columnBody

def diagonalOps : Ops :=
  [.const r[65] 0, .const r[64] 1, .add r[50] r[71] r[65], .add r[62] r[71] r[65]]

/-- Use the loaded signed word to zero the column index. This exposes
its magnitude to the arithmetic operand check at the next instruction. -/
def headOps : Ops :=
  [.add r[60] r[55] r[65], .add r[61] r[75] r[65], .add r[63] r[210] r[65],
   .load r[20] r[73], .sub r[62] r[20] r[20]]

def start : Text := .seq (block diagonalOps) (.seq productText (block headOps))
def header : Text := .seq start (.seq normalize (block putOps))
def core : Text := .seq header columns

def setupOps : Ops :=
  [.const r[65] 0, .add r[71] r[211] r[65], .add r[72] r[212] r[65],
   .add r[73] r[213] r[65], .add r[75] r[215] r[65]]

/-- Fixed text for one complete row. No word budget is a program argument. -/
def text : Text := .seq (block setupOps) core

def width (n w : ℕ) := w + w + n + 1
def normTicks (n w : ℕ) := 1 + (22 + 12 * width n w)
def dotTicks (n : ℕ) := 2 + (n * (9+3) + 3)
def coeffTicks (n w : ℕ) := 1 + (1 + (dotTicks n + normTicks n w))
def bodyTicks (n w : ℕ) := coeffTicks n w + (4 + 2)
def headTicks (n w : ℕ) := (4 + (7 + 5)) + (normTicks n w + 4)
def coreTicks (n w : ℕ) := headTicks n w + (n * (bodyTicks n w + 3) + 3)
def ticks (n w : ℕ) := 5 + coreTicks n w

theorem ticks_eq (n w : ℕ) :
    ticks n w = 24*n^2 + 24*n*w + 63*n + 24*w + 63 := by
  unfold ticks coreTicks headTicks bodyTicks coeffTicks dotTicks normTicks width
  ring

theorem clean : coinFree (lowered text) = true := rfl
theorem text_size : (lowered text).size = 120 := rfl

/-- Scratch below a given exclusive limit and the compiler control cell. -/
def bankSet (h : ℕ) : Finset ℕ := Finset.Ico 20 h ∪ {256}

def footprint (h p len : ℕ) := bankSet h ∪ rg p len
def rowLen (n : ℕ) := 2 + 2*n
def writes (p n : ℕ) := footprint 76 p (rowLen n)

@[simp] theorem mem_bankSet {x h : ℕ} :
    x ∈ bankSet h ↔ 20 ≤ x ∧ x < h ∨ x = 256 := by
  simp only [bankSet, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]

theorem control (h : ℕ) : ctl ∈ bankSet h := mem_bankSet.mpr (.inr rfl)

@[simp] theorem mem_footprint {x h p len : ℕ} :
    x ∈ footprint h p len ↔ (20 ≤ x ∧ x < h ∨ x = 256) ∨ p ≤ x ∧ x < p+len := by
  simp only [footprint, Finset.mem_union, mem_bankSet, mem_rg]

theorem bank_le {a h : ℕ} (e : a ≤ h) : bankSet a ⊆ bankSet h := by
  intro x hx
  rw [mem_bankSet] at hx ⊢
  omega

theorem bank_sub {a h p len : ℕ} (e : a ≤ h) : bankSet a ⊆ footprint h p len :=
  (bank_le e).trans Finset.subset_union_left

theorem foot_le {a h p q len size : ℕ} (e : a ≤ h) (l : q ≤ p) (r : p+len ≤ q+size) :
    footprint a p len ⊆ footprint h q size :=
  Finset.union_subset_union (bank_le e) (rg_subset l r)

/-- Sequence a small-footprint computation without losing its frame in
the continuation. -/
theorem thenRun {W : Window} {s t : Text} {m : Memory} {i j : ℕ} {E F : Finset ℕ}
    {P Q : Memory → Prop} (a : Runs W s m i E P) (sub : E ⊆ F)
    (b : ∀ u, SameOutside E m u → P u → Runs W t u j F Q) :
    Runs W (.seq s t) m (i+j) F Q := by
  simpa only [Finset.union_eq_right.mpr sub] using a.seq b

#print axioms text
#print axioms clean
#print axioms ticks_eq
end CVPRelease.ShearRAM
