import ExactCVP.ReleaseRoll
import ExactCVP.ReleaseAttempt
import ExactCVP.ReleaseSetup

/-!
# Shifted scalar sampler on a resident tape

Register 225 is the next tag. Register 245 counts down from the cap in 235
and 246 counts attempted slots, including invalid proposals. A success
clears the guard and copies the candidate into 244. Register 242 distinguishes
a successful draw of the mode from exhaustion.
-/

namespace CVPRelease.ScalarLoop

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open ScalarBounds (ratBits attempts)
open RSA.Machine.Primitives

/-- Initialize every loop variable, including the fallback. -/
def initOps : Ops :=
  [.const r[242] 0, .add r[244] r[230] r[242], .add r[245] r[235] r[242], .const r[246] 0]

def countOps : Ops :=
  [.const r[247] 1, .sub r[245] r[245] r[247], .add r[246] r[246] r[247]]

def saveOps : Ops := [.const r[245] 0, .add r[244] r[243] r[245]]

/-- Either arm takes three instructions, including the test. -/
def selectText : Text := .ifPos r[242] (block saveOps) .skip

def body : Text :=
  .seq (.seq Roll.rollText Attempt.text) (.seq (block countOps) selectText)

def loopText : Text := .whilePos r[245] body

/-- The entire scalar call. There are no embedded sampler parameters. -/
def text : Text := .seq Setup.text (.seq (block initOps) loopText)

theorem text_clean : coinFree (lowered text) = true := rfl
theorem text_size : (lowered text).size = 272 := rfl

def auxWrites : Finset ℕ := {242, 244, 245, 246, 247, 256}
def loopWrites : Finset ℕ := (Roll.writes ∪ Attempt.writes) ∪ auxWrites
def writes : Finset ℕ := Setup.writes ∪ loopWrites

theorem aux_subset : auxWrites ⊆ loopWrites := Finset.subset_union_right
theorem control_mem : ctl ∈ loopWrites := aux_subset (by decide)

theorem mem_aux {a : ℕ} :
    a ∈ auxWrites ↔ a = 242 ∨ (244 ≤ a ∧ a ≤ 247) ∨ a = 256 := by
  simp only [auxWrites, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem mem_loop {a : ℕ} :
    a ∈ loopWrites ↔ (20 ≤ a ∧ a < 32) ∨ (47 ≤ a ∧ a < 49) ∨
      (200 ≤ a ∧ a < 204) ∨ (210 ≤ a ∧ a < 213) ∨ a = 225 ∨
      (240 ≤ a ∧ a ≤ 247) ∨ a = 256 := by
  simp only [loopWrites, Finset.mem_union, Roll.writes_spec, Attempt.mem_writes, mem_aux]
  omega

theorem mem_writes {a : ℕ} :
    a ∈ writes ↔ (20 ≤ a ∧ a < 32) ∨ (47 ≤ a ∧ a < 49) ∨
      (200 ≤ a ∧ a < 204) ∨ (210 ≤ a ∧ a < 213) ∨ a = 225 ∨
      (230 ≤ a ∧ a ≤ 236) ∨ (240 ≤ a ∧ a ≤ 247) ∨ a = 256 := by
  rw [writes, Finset.mem_union, Setup.mem_writes, mem_loop]
  omega

theorem writes_allowed :
    writes ⊆ rg 20 80 ∪ rg 200 16 ∪ rg 225 25 ∪ {256} := by
  intro i hi
  rw [mem_writes] at hi
  simp only [Finset.mem_union, mem_rg, Finset.mem_singleton]
  omega

/-- The polynomial width is shared by setup, both readers and the attempt. -/
def width (t : ℕ) := Attempt.width t

theorem width_eq (t : ℕ) :
    width t = 4096 * (10*t+94)^2 + 10*(5*t+44) +
      (4096 * (10*t+94)^2 + 20*(5*t+44) + 2)^2 + 1 :=
  Attempt.width_eq t

theorem setup_le (w p : ℕ) : Setup.wordBound w p ≤ width (w+p) := by
  rw [Setup.wordBound, width_eq]
  omega

def bodyTicks (q c : ℚ) (p : ℕ) :=
  (Roll.ticks (blockSize q c p) + Attempt.ticks p) + (3 + 3)

/-- The three steps per iteration are the guard and the back edge.
The last three steps pay for the failed test and the exit transfer. -/
def ticksFor (q c : ℚ) (w p used : ℕ) :=
  Setup.tickBound w p + (4 + (used * (bodyTicks q c p + 3) + 3))

def ticks (q c : ℚ) (w p : ℕ) := ticksFor q c w p (attempts p)

def polynomial (w p : ℕ) :=
  20*w + 21*p + 325 + 774840978 * Nat.pow (p+3) 2 * (9*w + 639*p + 8392)

theorem ticks_le {q : ℚ} (c : ℚ) {w p : ℕ} (hq : 0 < q) (hw : ratBits q ≤ w)
    (hp : 1 ≤ p) : ticks q c w p ≤ polynomial w p := by
  have per : bodyTicks q c p + 3 ≤ 9*w + 639*p + 8392 := by
    unfold bodyTicks Roll.ticks Attempt.ticks
    have := Setup.block_le hq hw hp c
    omega
  have cap := Nat.mul_le_mul_left (attempts p) per
  unfold ticks ticksFor Setup.tickBound polynomial
  change _ ≤ 20*w + 21*p + 325 + attempts p * _
  omega

end CVPRelease.ScalarLoop
