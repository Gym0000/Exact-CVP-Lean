import ExactCVP.ReleaseBackGrowth
import ExactCVP.ReleaseScoreRAM

/-!
# Signed back substitution on resident data

The header in 210 through 217 holds n, k, matrix base, target base, output
base, target stride, optional offset base and a flag (0 or 1), in order.
The matrix uses stride n. Register 216 is ignored when the flag is zero.

The first countdown clears the whole output. The second counts down from
k in 26. Across calls to the score kernel, 25 holds one, 28 points to the
output and 202 holds n. The kernel reads row pointer 27 and returns in 22.
-/

namespace CVPRelease.BackRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

open RSA.Machine.Primitives

def initOps : Ops :=
  [.const ⟨25, by decide⟩ 1,
   .mul ⟨26, by decide⟩ ⟨210, by decide⟩ ⟨25, by decide⟩,
   .mul ⟨202, by decide⟩ ⟨210, by decide⟩ ⟨25, by decide⟩,
   .mul ⟨28, by decide⟩ ⟨214, by decide⟩ ⟨25, by decide⟩,
   .const ⟨22, by decide⟩ 0]

def decOps : Ops := [.sub ⟨26, by decide⟩ ⟨26, by decide⟩ ⟨25, by decide⟩]

def putOps : Ops :=
  [.add ⟨29, by decide⟩ ⟨28, by decide⟩ ⟨26, by decide⟩,
   .store ⟨29, by decide⟩ ⟨22, by decide⟩]

def clearBody : Text := .seq (block decOps) (block putOps)

def clearText : Text := .seq (block initOps) (.whilePos ⟨26, by decide⟩ clearBody)

def startOps : Ops := [.mul ⟨26, by decide⟩ ⟨211, by decide⟩ ⟨25, by decide⟩]

/-- Load this row's diagonal into 23 and the strided target into 24. -/
def readOps : Ops :=
  [.add ⟨23, by decide⟩ ⟨27, by decide⟩ ⟨26, by decide⟩,
   .load ⟨23, by decide⟩ ⟨23, by decide⟩,
   .mul ⟨24, by decide⟩ ⟨26, by decide⟩ ⟨215, by decide⟩,
   .add ⟨24, by decide⟩ ⟨213, by decide⟩ ⟨24, by decide⟩,
   .load ⟨24, by decide⟩ ⟨24, by decide⟩]

def defaultOps : Ops := [.const ⟨21, by decide⟩ 0]

def shiftOps : Ops :=
  [.add ⟨21, by decide⟩ ⟨216, by decide⟩ ⟨26, by decide⟩,
   .load ⟨21, by decide⟩ ⟨21, by decide⟩]

/-- The taken branch has the same length as the exit transfer. -/
def chooseText : Text := .ifPos ⟨217, by decide⟩ (block shiftOps) .skip

def shiftText : Text := .seq (block defaultOps) chooseText

/-- Signed Euclidean division, with the displacement added after rounding. -/
def roundOps : Ops :=
  [.const ⟨20, by decide⟩ 2,
   .sub ⟨22, by decide⟩ ⟨24, by decide⟩ ⟨22, by decide⟩,
   .mul ⟨22, by decide⟩ ⟨20, by decide⟩ ⟨22, by decide⟩,
   .add ⟨22, by decide⟩ ⟨22, by decide⟩ ⟨23, by decide⟩,
   .mul ⟨23, by decide⟩ ⟨20, by decide⟩ ⟨23, by decide⟩,
   .ediv ⟨22, by decide⟩ ⟨22, by decide⟩ ⟨23, by decide⟩,
   .add ⟨22, by decide⟩ ⟨22, by decide⟩ ⟨21, by decide⟩]

def valueText : Text :=
  .seq (.seq ScoreRAM.dotText (block readOps)) (.seq shiftText (block roundOps))

def rowBody : Text := .seq (block ScoreRAM.rowOps) (.seq valueText (block putOps))

def reverseText : Text := .seq (block startOps) (.whilePos ⟨26, by decide⟩ rowBody)

/-- One returning fragment for all dimensions, cuts, strides and both modes. -/
def backText : Text := .seq clearText reverseText

def backProgram (pc : ℕ) : LinftySVP.Algorithm.Program := fragment ctl (lowered backText) pc

theorem back_clean : coinFree (lowered backText) = true := rfl
theorem back_size : (lowered backText).size = 57 := rfl

def clearTicks (n : ℕ) := 5 + (n*(3+3)+3)
def valueTicks (n : ℕ) := (ScoreRAM.dotTicks n + 5) + (4 + 7)
def rowTicks (n : ℕ) := 3 + (valueTicks n + 2)
def reverseTicks (n k : ℕ) := 1 + (k*(rowTicks n + 3)+3)
def backTicks (n k : ℕ) := clearTicks n + reverseTicks n k

theorem ticks_eq (n k : ℕ) : backTicks n k = 6*n + k*(10*n+30) + 12 := by
  unfold backTicks clearTicks reverseTicks rowTicks valueTicks ScoreRAM.dotTicks
  ring

theorem ticks_le (n k : ℕ) : backTicks n k ≤ 30*((k+1)*(n+1)) := by
  rw [ticks_eq]
  nlinarith [Nat.zero_le (k*n)]

def scratch : Finset ℕ := insert 202 Edge.controlWrites
def writes (out n : ℕ) := scratch ∪ rg out n

theorem mem_scratch {a : ℕ} :
    a ∈ scratch ↔ a = 202 ∨ (20 ≤ a ∧ a < 30) ∨ a = 256 := by
  rw [scratch, Finset.mem_insert, Edge.mem_controlWrites]

theorem mem_writes {a out n : ℕ} :
    a ∈ writes out n ↔ (a = 202 ∨ (20 ≤ a ∧ a < 30) ∨ a = 256) ∨
      (out ≤ a ∧ a < out+n) := by
  rw [writes, Finset.mem_union, mem_scratch, mem_rg]

theorem space {out n : ℕ} (high : 256 < out) : (writes out n).card = n + 12 := by
  have dis : Disjoint scratch (rg out n) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    rw [mem_scratch] at ha
    rw [mem_rg] at hb
    omega
  rw [writes, Finset.card_union_of_disjoint dis, show scratch.card = 12 by decide]
  simp [rg, Nat.add_comm]

#print axioms backText
#print axioms backProgram
#print axioms ticks_eq
#print axioms space

end CVPRelease.BackRAM
