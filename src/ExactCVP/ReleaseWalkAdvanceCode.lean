import ExactCVP.ReleaseWalkAdvanceArithmetic

/-!
# The post-vote text

The same sequence of direct instructions executes for every reply. All
scratch reads follow local writes. The tentative best lives in 33 until
the new old sum and the new best have both been computed.
-/

namespace CVPRelease.WalkAdvance

open WalkState
open LinftySVP.Algorithm (Memory bits Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

/-- Registers 20 and 21 keep the literals one and three throughout.
23, 24 and 25 are the last-test flag, level closure flag and hit bit. -/
def markOps : Ops :=
  [.const ⟨20, by decide⟩ 1,
   .const ⟨21, by decide⟩ 3,
   .const ⟨22, by decide⟩ 6,
   .ediv ⟨23, by decide⟩ ⟨247, by decide⟩ ⟨22, by decide⟩,
   .ediv ⟨24, by decide⟩ ⟨246, by decide⟩ ⟨21, by decide⟩,
   .mul ⟨24, by decide⟩ ⟨23, by decide⟩ ⟨24, by decide⟩,
   .add ⟨25, by decide⟩ ⟨248, by decide⟩ ⟨229, by decide⟩,
   .mul ⟨26, by decide⟩ ⟨248, by decide⟩ ⟨229, by decide⟩,
   .sub ⟨25, by decide⟩ ⟨25, by decide⟩ ⟨26, by decide⟩]

/-- Test for an empty best using division by its successor. -/
def saveOps : Ops :=
  [.add ⟨26, by decide⟩ ⟨249, by decide⟩ ⟨20, by decide⟩,
   .ediv ⟨26, by decide⟩ ⟨20, by decide⟩ ⟨26, by decide⟩,
   .mul ⟨27, by decide⟩ ⟨23, by decide⟩ ⟨25, by decide⟩,
   .mul ⟨27, by decide⟩ ⟨27, by decide⟩ ⟨26, by decide⟩,
   .add ⟨28, by decide⟩ ⟨243, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨27, by decide⟩ ⟨27, by decide⟩ ⟨28, by decide⟩,
   .add ⟨33, by decide⟩ ⟨249, by decide⟩ ⟨27, by decide⟩]

/-- 26 records presence, 28 descent, 29 a sibling change and 30 whether
the current child is retained. Both reciprocal tests use positive divisors. -/
def selectOps : Ops :=
  [.add ⟨26, by decide⟩ ⟨33, by decide⟩ ⟨20, by decide⟩,
   .ediv ⟨26, by decide⟩ ⟨20, by decide⟩ ⟨26, by decide⟩,
   .sub ⟨26, by decide⟩ ⟨20, by decide⟩ ⟨26, by decide⟩,
   .add ⟨27, by decide⟩ ⟨241, by decide⟩ ⟨20, by decide⟩,
   .ediv ⟨27, by decide⟩ ⟨20, by decide⟩ ⟨27, by decide⟩,
   .sub ⟨27, by decide⟩ ⟨20, by decide⟩ ⟨27, by decide⟩,
   .mul ⟨28, by decide⟩ ⟨24, by decide⟩ ⟨26, by decide⟩,
   .mul ⟨28, by decide⟩ ⟨28, by decide⟩ ⟨27, by decide⟩,
   .sub ⟨29, by decide⟩ ⟨23, by decide⟩ ⟨24, by decide⟩,
   .sub ⟨30, by decide⟩ ⟨20, by decide⟩ ⟨29, by decide⟩,
   .sub ⟨30, by decide⟩ ⟨30, by decide⟩ ⟨28, by decide⟩]

/-- Commit the phase, index and OR. On a stop the index remains six. -/
def phaseOps : Ops :=
  [.sub ⟨31, by decide⟩ ⟨24, by decide⟩ ⟨28, by decide⟩,
   .add ⟨32, by decide⟩ ⟨20, by decide⟩ ⟨26, by decide⟩,
   .mul ⟨255, by decide⟩ ⟨31, by decide⟩ ⟨32, by decide⟩,
   .sub ⟨31, by decide⟩ ⟨20, by decide⟩ ⟨23, by decide⟩,
   .add ⟨247, by decide⟩ ⟨247, by decide⟩ ⟨31, by decide⟩,
   .mul ⟨247, by decide⟩ ⟨247, by decide⟩ ⟨30, by decide⟩,
   .mul ⟨248, by decide⟩ ⟨25, by decide⟩ ⟨30, by decide⟩]

/-- Replace the old sum by adding a masked signed difference. The
divisor for the scale is one or two. Leave the complement of 28 in 31. -/
def levelOps : Ops :=
  [.sub ⟨241, by decide⟩ ⟨241, by decide⟩ ⟨28, by decide⟩,
   .add ⟨31, by decide⟩ ⟨20, by decide⟩ ⟨28, by decide⟩,
   .ediv ⟨242, by decide⟩ ⟨242, by decide⟩ ⟨31, by decide⟩,
   .sub ⟨31, by decide⟩ ⟨33, by decide⟩ ⟨20, by decide⟩,
   .sub ⟨31, by decide⟩ ⟨31, by decide⟩ ⟨245, by decide⟩,
   .mul ⟨31, by decide⟩ ⟨28, by decide⟩ ⟨31, by decide⟩,
   .add ⟨245, by decide⟩ ⟨245, by decide⟩ ⟨31, by decide⟩,
   .sub ⟨31, by decide⟩ ⟨20, by decide⟩ ⟨28, by decide⟩,
   .mul ⟨249, by decide⟩ ⟨33, by decide⟩ ⟨31, by decide⟩]

def goalOps : Ops :=
  [.add ⟨246, by decide⟩ ⟨246, by decide⟩ ⟨29, by decide⟩,
   .mul ⟨246, by decide⟩ ⟨246, by decide⟩ ⟨31, by decide⟩,
   .add ⟨243, by decide⟩ ⟨245, by decide⟩ ⟨245, by decide⟩,
   .add ⟨243, by decide⟩ ⟨243, by decide⟩ ⟨246, by decide⟩]

/-- Compute the block count from 211 in register 34 and combine it with
the already committed index. This also runs on both stopping paths. -/
def testOps : Ops :=
  [.mul ⟨31, by decide⟩ ⟨211, by decide⟩ ⟨211, by decide⟩,
   .mul ⟨31, by decide⟩ ⟨31, by decide⟩ ⟨31, by decide⟩,
   .mul ⟨31, by decide⟩ ⟨31, by decide⟩ ⟨211, by decide⟩,
   .mul ⟨34, by decide⟩ ⟨31, by decide⟩ ⟨31, by decide⟩,
   .sub ⟨31, by decide⟩ ⟨34, by decide⟩ ⟨21, by decide⟩,
   .const ⟨32, by decide⟩ 2,
   .add ⟨32, by decide⟩ ⟨247, by decide⟩ ⟨32, by decide⟩,
   .ediv ⟨32, by decide⟩ ⟨32, by decide⟩ ⟨21, by decide⟩,
   .mul ⟨32, by decide⟩ ⟨32, by decide⟩ ⟨31, by decide⟩,
   .add ⟨244, by decide⟩ ⟨32, by decide⟩ ⟨247, by decide⟩]

def ops : Ops :=
  markOps ++ (saveOps ++ (selectOps ++ (phaseOps ++ (levelOps ++ (goalOps ++ testOps)))))

def text : Text := block ops

def ticks : ℕ := 57

theorem length_ops : ops.length = ticks := rfl
theorem text_size : (lowered text).size = ticks := rfl
theorem deterministic : RSA.Machine.Primitives.coinFree (lowered text) = true := rfl

/-- No call, jump or compiler control write is needed. -/
def writes : Finset ℕ :=
  ⟨[20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34,
    241, 242, 243, 244, 245, 246, 247, 248, 249, 255], by decide⟩

theorem mem_writes {i : ℕ} :
    i ∈ writes ↔ (20 ≤ i ∧ i ≤ 34) ∨ (241 ≤ i ∧ i ≤ 249) ∨ i = 255 := by
  simp [writes]
  omega

/-- One window for all paths. The unused pointer and the exclusive
upper bound coincide, so no array space is reserved. -/
def window (h P : ℕ) : Window := ⟨258, 258, width h P, by decide⟩

theorem operand_width (h P : ℕ) :
    ((window h P).env 0).width = width h P + 11 := by
  change width h P + LinftySVP.Algorithm.addressBits (max 258 0) + 2 = _
  rw [show LinftySVP.Algorithm.addressBits (max 258 0) = 9 by decide]

#print axioms ops
#print axioms text
#print axioms ticks
#print axioms writes
#print axioms window
#print axioms deterministic
#print axioms text_size

end CVPRelease.WalkAdvance
