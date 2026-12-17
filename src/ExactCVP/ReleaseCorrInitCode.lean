import ExactCVP.ReleaseCorrection
import ExactCVP.ReleaseEdge

/-!
# High correction workspace on the public RAM

The eight input registers survive. Scratch is confined to 8–13 and the
compiler control word 256. The two copies and the zero fill share the
same descending address calculation. The fill has no indirect load.
-/

namespace CVPRelease.CorrInit

open LinftySVP.Algorithm (Program State Memory run bits space WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun RowAt Observed Log)
open Correction (count)

open RSA.Machine.Primitives (coinFree)

/-- Parameters in registers 102–105 and 107. Dimensions and move count
are supplied by the types of the data and the length of the move list. -/
structure Config where
  base : ℕ
  matrixBase : ℕ
  targetBase : ℕ
  moveBase : ℕ
  cap : ℕ

namespace Config

def desc (p : Config) (N : ℕ) := p.base + N
def coeff (p : Config) (N : ℕ) := p.desc N + 10
def cp (p : Config) (N n : ℕ) := p.coeff N + N*n
def up (p : Config) (n : ℕ) := p.moveBase - n

def layout (p : Config) (N n : ℕ) : CVPBase.Distance.Rows.Layout :=
  ⟨p.matrixBase, p.targetBase, p.coeff N, n⟩

/-- The initializer touches no payload. The four large scalar values
are priced by their bit lengths, even for zero rows or columns. -/
def window (p : Config) (m : ℕ) : Window :=
  ⟨258, max p.moveBase (max p.matrixBase (max p.targetBase (max m p.cap))), 0, by decide⟩

end Config

/-- Copy the seven unmodified header values, using a local zero. -/
def scalarOps : Ops :=
  [.const ⟨8, by decide⟩ 0,
   .add ⟨18, by decide⟩ ⟨100, by decide⟩ ⟨8, by decide⟩,
   .add ⟨19, by decide⟩ ⟨101, by decide⟩ ⟨8, by decide⟩,
   .add ⟨20, by decide⟩ ⟨103, by decide⟩ ⟨8, by decide⟩,
   .add ⟨21, by decide⟩ ⟨104, by decide⟩ ⟨8, by decide⟩,
   .add ⟨23, by decide⟩ ⟨101, by decide⟩ ⟨8, by decide⟩,
   .add ⟨26, by decide⟩ ⟨102, by decide⟩ ⟨8, by decide⟩,
   .add ⟨28, by decide⟩ ⟨107, by decide⟩ ⟨8, by decide⟩]

/-- Compute N, the first candidate, the current point and the prepended row. -/
def pointerOps : Ops :=
  [.const ⟨8, by decide⟩ 1,
   .add ⟨27, by decide⟩ ⟨106, by decide⟩ ⟨8, by decide⟩,
   .add ⟨22, by decide⟩ ⟨26, by decide⟩ ⟨27, by decide⟩,
   .const ⟨8, by decide⟩ 10,
   .add ⟨22, by decide⟩ ⟨22, by decide⟩ ⟨8, by decide⟩,
   .mul ⟨24, by decide⟩ ⟨27, by decide⟩ ⟨19, by decide⟩,
   .add ⟨24, by decide⟩ ⟨22, by decide⟩ ⟨24, by decide⟩,
   .sub ⟨25, by decide⟩ ⟨105, by decide⟩ ⟨19, by decide⟩]

def headerText : Text := .seq (block scalarOps) (block pointerOps)

/-- 8 is one, 9 counts down, 10 and 11 hold destination and source.
In zero mode a literal replaces the load, irrespective of old memory. -/
def rowOps (copy : Bool) : Ops :=
  [.sub ⟨9, by decide⟩ ⟨9, by decide⟩ ⟨8, by decide⟩,
   .add ⟨12, by decide⟩ ⟨11, by decide⟩ ⟨9, by decide⟩,
   if copy then .load ⟨12, by decide⟩ ⟨12, by decide⟩ else .const ⟨12, by decide⟩ 0,
   .add ⟨13, by decide⟩ ⟨10, by decide⟩ ⟨9, by decide⟩,
   .store ⟨13, by decide⟩ ⟨12, by decide⟩]

def rowLoop (copy : Bool) : Text := .whilePos ⟨9, by decide⟩ (block (rowOps copy))

def backupOps : Ops :=
  [.const ⟨8, by decide⟩ 1,
   .const ⟨9, by decide⟩ 8,
   .add ⟨10, by decide⟩ ⟨26, by decide⟩ ⟨27, by decide⟩,
   .const ⟨11, by decide⟩ 18]

def fillOps : Ops :=
  [.const ⟨8, by decide⟩ 1,
   .mul ⟨9, by decide⟩ ⟨19, by decide⟩ ⟨8, by decide⟩,
   .mul ⟨10, by decide⟩ ⟨25, by decide⟩ ⟨8, by decide⟩,
   .const ⟨11, by decide⟩ 0]

/-- Register 108 supplies the source of a subsequent point replacement. -/
def replaceOps : Ops :=
  [.const ⟨8, by decide⟩ 1,
   .mul ⟨9, by decide⟩ ⟨19, by decide⟩ ⟨8, by decide⟩,
   .mul ⟨10, by decide⟩ ⟨24, by decide⟩ ⟨8, by decide⟩,
   .mul ⟨11, by decide⟩ ⟨108, by decide⟩ ⟨8, by decide⟩]

def backupText : Text := .seq (block backupOps) (rowLoop true)
def fillText : Text := .seq (block fillOps) (rowLoop false)
def replaceText : Text := .seq (block replaceOps) (rowLoop true)
def initText : Text := .seq headerText (.seq backupText fillText)

def program (text : Text) (pc : ℕ) : Program := fragment ctl (lowered text) pc
def initProgram := program initText
def replaceProgram := program replaceText

/-- Fall through directly to the existing cap-preserving caller. -/
def withCaller (text : Text) (pc : ℕ) : Program :=
  program text pc ++ Correction.caller (pc + (lowered text).size)

def rowTicks (n : ℕ) := n * (5+3) + 3
def replaceTicks (n : ℕ) := 4 + rowTicks n
def initTicks (n : ℕ) := 16 + (replaceTicks 8 + replaceTicks n)

def scratch : Finset ℕ := rg 8 6 ∪ {256}
def rowWrites (dst n : ℕ) := scratch ∪ rg dst n
def headerWrites : Finset ℕ := {8} ∪ rg 18 11
def initWrites (p : Config) (N n : ℕ) :=
  headerWrites ∪ (rowWrites (p.desc N) 8 ∪ rowWrites (p.up n) n)

theorem mem_scratch {a : ℕ} : a ∈ scratch ↔ (8 ≤ a ∧ a < 14) ∨ a = 256 := by
  simp only [scratch, Finset.mem_union, mem_rg, Finset.mem_singleton]

theorem mem_rowWrites {a dst n : ℕ} :
    a ∈ rowWrites dst n ↔ ((8 ≤ a ∧ a < 14) ∨ a = 256) ∨ dst ≤ a ∧ a < dst+n := by
  simp only [rowWrites, Finset.mem_union, mem_scratch, mem_rg]

theorem mem_headerWrites {a : ℕ} :
    a ∈ headerWrites ↔ a = 8 ∨ (18 ≤ a ∧ a < 29) := by
  simp only [headerWrites, Finset.mem_union, mem_rg, Finset.mem_singleton]

theorem mem_initWrites {p : Config} {a N n : ℕ} :
    a ∈ initWrites p N n ↔ ((8 ≤ a ∧ a < 14) ∨ a = 256) ∨ (18 ≤ a ∧ a < 29) ∨
      (p.desc N ≤ a ∧ a < p.desc N + 8) ∨ (p.up n ≤ a ∧ a < p.up n+n) := by
  simp only [initWrites, Finset.mem_union, mem_headerWrites, mem_rowWrites]
  omega

theorem init_clean : coinFree (lowered initText) = true := rfl
theorem replace_clean : coinFree (lowered replaceText) = true := rfl
theorem init_size : (lowered initText).size = 44 := rfl
theorem replace_size : (lowered replaceText).size = 14 := rfl
theorem init_length (pc : ℕ) : (initProgram pc).length = 44 := by
  rfl
theorem replace_length (pc : ℕ) : (replaceProgram pc).length = 14 := by
  rfl

theorem ticks (n : ℕ) : initTicks n = 8*n+94 ∧ replaceTicks n = 8*n+7 := by
  unfold initTicks replaceTicks rowTicks
  omega

#print axioms initText
#print axioms replaceText
#print axioms initProgram
#print axioms replaceProgram
#print axioms withCaller
#print axioms init_clean
#print axioms replace_clean
#print axioms ticks

end CVPRelease.CorrInit
