import ExactCVP.ReleaseForestArgsSchedule
import ExactCVP.ReleaseForestArgsExact

/-!
# Returning batch initializer

The physical counters own 20–22 and the compiler control cell. The constant
one, logarithm, padding and four times the padding live in 23–26. The
remaining arithmetic uses 27–30. Cell 117 doubles as the zero source.
The code never dereferences a high pointer.
-/

namespace CVPRelease.ForestArgs

open LinftySVP.Algorithm (bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

def seedOps : Ops :=
  [.const r[117] 0, .const r[23] 1, .add r[20] r[140] r[140], .sub r[20] r[20] r[23]]

def padOps : Ops :=
  [.add r[24] r[21] r[117], .sub r[25] r[140] r[23], .ediv r[25] r[25] r[24],
   .add r[25] r[25] r[23], .const r[26] 4, .mul r[26] r[26] r[25]]

def setupText : Text := .seq (block seedOps) (.seq Setup.sizeText (block padOps))

def shapeOps : Ops :=
  [.add r[100] r[142] r[117], .const r[27] 15, .mul r[27] r[27] r[100],
   .sub r[101] r[141] r[27], .add r[118] r[146] r[117]]

/-- Adding the quotient of one by i+1 before subtracting one handles i=0. -/
def indexOps : Ops :=
  [.const r[27] 24, .mul r[27] r[27] r[24], .mul r[27] r[27] r[144],
   .add r[28] r[144] r[23], .ediv r[28] r[23] r[28], .add r[27] r[27] r[28],
   .sub r[102] r[27] r[23]]

def shapeText : Text := .seq (block shapeOps) (block indexOps)

def arrivalOps : Ops :=
  [.sub r[20] r[141] r[142], .add r[20] r[20] r[26]]

def capOps : Ops :=
  [.add r[103] r[21] r[117], .const r[27] 19, .mul r[27] r[27] r[142],
   .add r[20] r[143] r[27], .add r[20] r[20] r[26]]

def saveOps : Ops :=
  [.add r[116] r[21] r[117], .add r[20] r[25] r[117]]

def powerText : Text :=
  .seq (block arrivalOps) (.seq Setup.powText
    (.seq (block capOps) (.seq Setup.powText (.seq (block saveOps) Setup.powText))))

/-- Form both counts and multiply by complementary bits. Neither count is
ever used as a loop guard. -/
def originalOps : Ops :=
  [.const r[27] 2, .add r[27] r[145] r[27], .add r[27] r[140] r[27],
   .const r[28] 32, .mul r[27] r[28] r[27], .sub r[28] r[23] r[147],
   .mul r[27] r[28] r[27]]

def auxiliaryOps : Ops :=
  [.const r[28] 16, .mul r[28] r[28] r[21], .add r[29] r[145] r[24],
   .add r[30] r[141] r[25], .add r[30] r[30] r[29], .add r[30] r[30] r[23],
   .mul r[28] r[28] r[30], .mul r[28] r[147] r[28], .add r[119] r[27] r[28]]

def reserveOps : Ops :=
  [.mul r[113] r[119] r[116], .mul r[113] r[113] r[141], .add r[113] r[118] r[113]]

def finishText : Text :=
  .seq (block originalOps) (.seq (block auxiliaryOps) (block reserveOps))

/-- A single fixed text for both entry conventions. -/
def text : Text := .seq setupText (.seq shapeText (.seq powerText finishText))

theorem text_clean : coinFree (lowered text) = true := rfl
theorem text_size : (lowered text).size = 87 := rfl

def image (pc : ℕ) := fragment ctl (lowered text) pc

def setupWrites : Finset ℕ := rg 20 7 ∪ {117, 256}
def shapeWrites : Finset ℕ := {27, 28, 100, 101, 102, 118}
def powerWrites : Finset ℕ := Setup.loopWrites ∪ {27, 103, 116}
def finishWrites : Finset ℕ := rg 27 4 ∪ {119, 113}

def writes : Finset ℕ := setupWrites ∪ (shapeWrites ∪ (powerWrites ∪ finishWrites))

theorem mem_writes {r : ℕ} : r ∈ writes ↔
    (20 ≤ r ∧ r ≤ 30) ∨ (100 ≤ r ∧ r ≤ 103) ∨ r = 113 ∨ (116 ≤ r ∧ r ≤ 119) ∨ r = 256 := by
  simp only [writes, setupWrites, shapeWrites, powerWrites, finishWrites, Setup.loopWrites,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
  omega

def setupTicks (x : Args) := 4 + ((1 + (x.ell*7 + 3)) + 6)
def powTicks (e : ℕ) := 1 + (e*6+3)
def powerTicks (x : Args) :=
  2 + (powTicks x.arrivalExp + (5 + (powTicks x.capExp + (2 + powTicks x.w))))
def ticks (x : Args) := setupTicks x + (12 + (powerTicks x + 19))

theorem ticks_eq (x : Args) :
    ticks x = 66 + 7*x.ell + 6*(x.arrivalExp + x.capExp + x.w) := by
  unfold ticks setupTicks powerTicks powTicks
  omega

theorem ticks_le (x : Args) : ticks x ≤ 128*x.scale := by
  rw [ticks_eq]
  have := x.ell_le
  have := x.w_le
  unfold Args.scale Args.arrivalExp Args.capExp
  omega

/-- Width and low-address conditions for embedding into a larger existing window. -/
structure Room (x : Args) (W : Window) : Prop where
  hi : 256 < W.hi
  wide : x.width ≤ (W.env 0).width

abbrev Mem := LinftySVP.Algorithm.Memory

structure Ready (x : Args) (m : Mem) : Prop extends Input x m where
  zero : m 117 = 0
  one : m 23 = 1
  log : m 24 = x.ell
  pad : m 25 = x.w
  four : m 26 = ((4*x.w : ℕ) : ℤ)

structure Shape (x : Args) (m : Mem) : Prop where
  split : m 100 = x.d
  suffix : m 101 = x.tail
  inner : m 102 = x.j
  base : m 118 = x.f

structure Powers (x : Args) (m : Mem) : Prop where
  records : m 103 = x.arrivals
  limit : m 116 = x.cap
  factor : m 21 = ((2^x.w : ℕ) : ℤ)
  control : m 256 = 1

structure Reservation (x : Args) (m : Mem) : Prop where
  remaining : m 119 = x.reps
  free : m 113 = x.frontier

/-- The inputs remain available for further tape and mark calculations. -/
structure Live (x : Args) (m : Mem) : Prop extends Ready x m, Header x m where
  factor : m 21 = ((2^x.w : ℕ) : ℤ)
  control : m 256 = 1

end CVPRelease.ForestArgs
