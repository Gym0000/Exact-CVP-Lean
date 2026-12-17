import ExactCVP.ReleaseWalkState
import ExactCVP.ReleaseTapeRAM
import ExactCVP.ReleaseSetupCounters

/-!
# Initializing the resident signed walk

The program has no input parameters. It prepares the cursor and the vote
before the random call, so the only remaining instruction after the call
is a copy of the packed word. The register used as zero is the newly
initialized target. Registers 200 and 204 supply the tape and wire pointers.
-/

namespace CVPRelease.WalkInit

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum

/-- Set the target to zero, supply both multiplier arguments, and copy
the height for the destructive bit counter and the header for the vote. -/
def loadOps : Ops :=
  [.const r[243] 0, .add r[202] r[210] r[243], .add r[203] r[240] r[243],
   .add r[20] r[240] r[243], .add r[219] r[204] r[243]]

/-- For positive height the first divisor is D / 16. The counter in 21
is log2(h) + 1, hence 16 times its sum with 12 is the repetition count. -/
def controlOps : Ops :=
  [.const r[22] 1, .sub r[241] r[240] r[22],
   .const r[22] 16, .ediv r[242] r[214] r[22],
   .const r[218] 12, .add r[218] r[21] r[218], .mul r[218] r[22] r[218]]

/-- Materialize test zero, old sum, child, index, false, none and ask. -/
def clearOps : Ops :=
  [.const r[244] 0, .const r[245] 0, .const r[246] 0, .const r[247] 0,
   .const r[248] 0, .const r[249] 0, .const r[255] 0]

def saveOps : Ops := [.add r[215] r[20] r[243]]

def prepare : Text :=
  .seq (block loadOps) (.seq Setup.sizeText (.seq (block controlOps) (block clearOps)))

/-- The whole returning text. Its internal branches are resolved at placement. -/
def text : Text := .seq prepare (.seq TapeRAM.multiplierText (block saveOps))

def code (pc : ℕ) : Program := TapeRAM.image text pc

theorem prepare_size : (lowered prepare).size = 29 := rfl
theorem text_size : (lowered text).size = 82 := rfl
theorem code_length (pc : ℕ) : (code pc).length = 82 := by
  rw [code, TapeRAM.image, fragment_length, text_size]

def prepareTicks (h : ℕ) := 5 + ((1 + (h.size * 7 + 3)) + (7 + 7))
def ticks (N h : ℕ) := prepareTicks h + (TapeRAM.multiplierTicks N h + 1)

def prepareWrites : Finset ℕ :=
  Setup.loopWrites ∪ {202, 203, 218, 219, 241, 242, 243, 244, 245, 246, 247, 248, 249, 255}

/-- Only the indicated tape outside the register bank may be overwritten. -/
def writes (tape N h : ℕ) :=
  prepareWrites ∪ (TapeRAM.multiplierWrites tape N h ∪ {215})

/-- A bound on the header's magnitude is unnecessary for execution.
The price below accounts for its actual bit length. -/
def window (N h p F : ℕ) : Window :=
  ⟨258, F, max (Walk.multiplierBits N h) p.size, by decide⟩

/-- The only data operands consumed by deterministic setup, plus the
read-only tape base passed through to the draw. -/
structure Args (m : Memory) (N h tape p : ℕ) : Prop where
  dim : m 210 = (N : ℤ)
  ht : m 240 = (h : ℤ)
  denom : m 214 = ((2^(h+3) : ℕ) : ℤ)
  ptr : m 200 = (tape : ℤ)
  header : m 204 = (p : ℤ)

variable {N h tape p F base dst : ℕ} {x : Block N} {m : Memory}

/-- The signed edges are proof parameters. Only the three encoded squares
are resident, and there is no restriction on the initial tape contents. -/
structure Input (m : Memory) (x : Block N) (base dst tape p F : ℕ) : Prop
    extends Args m N (height x) tape p where
  side : m 211 = (padSize N (height x) : ℤ)
  source : m 212 = (base : ℤ)
  fields : m 213 = (dst : ℤ)
  bank : m 220 = (F : ℤ)
  encoded : BlockABI.Encoded m base x
  clean : Guest.Clean F m
  dataHigh : 258 ≤ base
  tapeHigh : 258 ≤ tape
  fits : tape + Walk.multiplierBits N (height x) ≤ F
  separate : apart base (3 * (N*N)) tape (Walk.multiplierBits N (height x))

/-- The multiplier can now consume its own registers. -/
structure Staged (m : Memory) (N h tape p : ℕ) : Prop where
  args : TapeRAM.WalkArgs m tape N h
  cursor : (WalkState.State.initial h).At h (padSize N h) m
  rounds : m 218 = (Vote.repetitions (Signed.precision h) : ℤ)
  wire : m 219 = (p : ℤ)

theorem multiplier_length (N h : ℕ) :
    Walk.multiplierBits N h = (padSize N h).log2 * 10 + (h+3) := by
  rw [padSize, Nat.log2_two_pow]
  rfl

theorem height_room (N h : ℕ) : h + 13 ≤ Walk.multiplierBits N h := by
  rw [TapeRAM.walk_width]
  have := TapeRAM.exponent_pos (max N h)
  omega

theorem size_eq (pos : 0 < h) : h.size = h.log2 + 1 :=
  Nat.le_antisymm (WalkState.side_bits h)
    ((Nat.log2_lt pos.ne').mpr (Nat.lt_size_self h))

theorem vote_count (pos : 0 < h) :
    (16 : ℤ) * ((h.size : ℤ) + 12) = (Vote.repetitions (Signed.precision h) : ℤ) := by
  rw [size_eq pos, Signed.precision, Vote.repetitions]
  push_cast
  ring

theorem divide_denom (pos : 0 < h) :
    ((2^(h+3) : ℕ) : ℤ) / 16 = ((2^(h-1) : ℕ) : ℤ) := by
  rw [show h+3 = h-1+4 by omega, pow_add]
  exact (Int.natCast_ediv (2^(h-1)*16) 16).symm.trans
    (congrArg Nat.cast (Nat.mul_div_cancel (2^(h-1)) (by decide : 0 < 16)))

theorem initial_eq (pos : 0 < h) :
    WalkState.State.initial h = WalkState.State.start (h-1) (2^(h-1)) 0 := by
  cases h with
  | zero => contradiction
  | succ n => rfl

#print axioms text
#print axioms code
#print axioms ticks
#print axioms writes
#print axioms window

end CVPRelease.WalkInit
