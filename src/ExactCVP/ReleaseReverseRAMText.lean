import ExactCVP.ReleaseCenterRAM
import ExactCVP.ReleaseIntegerReverse
import ExactCVP.ReleaseSeriesRows

/-!
# Physical reverse sampler

The eight incoming registers are 248 (dimension), 249 (descending rows),
250 (vector), 251 (cut), 252 (ascending widths), 253 (tape), 254 (chunk
length), and 255 (precision). At return 249 points just past the rows
and 251 is zero. The only indirect stores target the prefix of the vector.
-/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)

/-- Copy the cut without consuming the reverse loop's counter. -/
def seedOps : Ops :=
  [.const r[21] 0, .const r[22] 1, .add r[20] r[251] r[21]]

def zeroOps : Ops :=
  [.sub r[20] r[20] r[22], .add r[23] r[250] r[20], .store r[23] r[21]]

def prologue : Text := .seq (block seedOps) (.whilePos r[20] (block zeroOps))

/-- Decrement to i, then form the pair address qs + 2i. -/
def indexOps : Ops :=
  [.const r[20] 1, .sub r[251] r[251] r[20], .add r[21] r[251] r[251],
   .add r[21] r[252] r[21]]

/-- The immediate arithmetic uses of both loads make their widths visible
in the instruction bounds even before the call starts. -/
def loadOps : Ops :=
  [.const r[22] 0, .load r[220] r[21], .add r[220] r[220] r[22],
   .add r[21] r[21] r[20], .load r[221] r[21], .add r[221] r[221] r[22],
   .add r[224] r[255] r[22]]

def cursorOps : Ops :=
  [.mul r[225] r[251] r[254], .add r[225] r[253] r[225]]

def prepare : Text := .seq (block indexOps) (.seq (block loadOps) (block cursorOps))

/-- Recompute the destination after the call since low temporaries have
been clobbered. Register 244 is stored even on exhaustion. -/
def saveOps : Ops := [.add r[20] r[250] r[251], .store r[20] r[244]]

def nextOps : Ops :=
  [.const r[20] 2, .add r[21] r[248] r[248], .add r[21] r[20] r[21],
   .add r[249] r[249] r[21]]

def body : Text := .seq prepare (.seq CenterRAM.callText (.seq (block saveOps) (block nextOps)))
def loop : Text := .whilePos r[251] body
def text : Text := .seq prologue loop

theorem text_clean : coinFree (lowered text) = true := rfl
theorem body_size : (lowered body).size = 367 := rfl
theorem text_size : (lowered text).size = 383 := rfl

/-- The row selected with `left` coordinates still to draw. -/
def rowAt (rows n k left : ℕ) := rows + (k-left) * (2+2*n)

theorem rowAt_first (rows n k : ℕ) : rowAt rows n k k = rows := by simp [rowAt]
theorem rowAt_end (rows n k : ℕ) : rowAt rows n k 0 = rows + k*(2+2*n) := rfl

theorem rowAt_step (rows n : ℕ) {k : ℕ} (i : Fin k) :
    rowAt rows n k i.val = rowAt rows n k (i.val+1) + (2+2*n) := by
  unfold rowAt
  rw [show k - i.val = k - (i.val+1) + 1 by omega, Nat.succ_mul, Nat.add_assoc]

/-- Direct writes and the compiler control cell. -/
def bankWrites : Finset ℕ := CenterRAM.callWrites ∪ {220, 221, 224, 249, 251}
def writes (vec k : ℕ) := bankWrites ∪ rg vec k
def oneWrites (dst : ℕ) := bankWrites ∪ {dst}

theorem bank_bound {j : ℕ} (hj : j ∈ bankWrites) :
    j ≤ 247 ∨ j = 249 ∨ j = 251 ∨ j = 256 := by
  simp only [bankWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with h | h
  · have := CenterRAM.call_allowed h
    simp only [Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton] at this
    omega
  · omega

theorem control_mem (vec k : ℕ) : ctl ∈ writes vec k :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (CenterRAM.scan_subset CenterRAM.scan_control)))

theorem one_subset (vec : ℕ) {k : ℕ} (i : Fin k) :
    oneWrites (vec+i.val) ⊆ writes vec k :=
  Finset.union_subset_union (Finset.Subset.refl _) (Finset.singleton_subset_iff.mpr
    (mem_rg.mpr ⟨Nat.le_add_right .., Nat.add_lt_add_left i.isLt _⟩))

def width (n H Y p : ℕ) := ScalarLoop.width (Y + centerGrowth n H p + p)
def prologueTicks (k : ℕ) := 3 + (k*(3+3)+3)
def bodyTicks (n H Y p : ℕ) :=
  13 + (CenterRAM.callTicks (CenterRAM.levelTicks n H Y p) (Y + centerGrowth n H p) p + (2+4))
def ticks (n k H Y p : ℕ) := prologueTicks k + (k*(bodyTicks n H Y p+3)+3)

theorem ticks_eq (n k H Y p : ℕ) :
    ticks n k H Y p =
      let B := Y + centerGrowth n H p
      9 + k * (25*n + 12*B + 73 + ScalarLoop.polynomial B p) := by
  unfold ticks prologueTicks bodyTicks CenterRAM.callTicks
  rw [CenterRAM.levelTicks_eq]
  dsimp only
  ring

#print axioms text
#print axioms ticks
#print axioms width
#print axioms rowAt
#print axioms text_clean

end CVPRelease.ReverseRAM
