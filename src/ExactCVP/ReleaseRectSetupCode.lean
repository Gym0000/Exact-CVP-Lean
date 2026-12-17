import ExactCVP.ReleaseRecoverRows
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleaseGroupBuild

/-!
# Rectangle entry from resident tables

The ports are a compact read-only register bank during setup. The only
indirect accesses are seven stores. The interval beginning at the old
frontier is reserved by advancing the padding address, without a fill.
-/
namespace CVPRelease.RectSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)
open CVP.Parameters renaming block → exponent

/-- Eight read-only array bases and the first free word. -/
structure Bank where
  coeff : ℕ
  mid : ℕ
  diff : ℕ
  other : ℕ
  shift : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  free : ℕ

def Bank.decoder (p : Bank) : RecoverRows.Bases :=
  ⟨p.coeff, p.mid, p.diff, p.other, p.shift, p.free⟩

def Bank.search (p : Bank) (n : ℕ) : FullTile.Locations :=
  ⟨p.x, p.y, p.z, p.free + n⟩

/-- All runtime scalar inputs. The coefficient table count is used to
type the provenance arrays, and need not be supplied to the program. -/
structure Ports (p : Bank) (n a b c d : ℕ) (m : Memory) : Prop where
  rank : m 120 = (n : ℤ)
  coeff : m 121 = (p.coeff : ℤ)
  mid : m 122 = (p.mid : ℤ)
  diff : m 123 = (p.diff : ℤ)
  other : m 124 = (p.other : ℤ)
  shift : m 125 = (p.shift : ℤ)
  free : m 126 = (p.free : ℤ)
  lenX : m 127 = (a : ℤ)
  lenY : m 128 = (b : ℤ)
  lenZ : m 129 = (c : ℤ)
  stride : m 130 = (d : ℤ)
  x : m 131 = (p.x : ℤ)
  y : m 132 = (p.y : ℤ)
  z : m 133 = (p.z : ℤ)

def divOps : Ops := [.const r[22] 10, .ediv r[20] r[120] r[22]]

def sideText : Text := .seq (block divOps) Setup.powText

/-- Register 21 holds the side produced by the loop. -/
def dimOps : Ops :=
  [.const r[20] 0, .add r[100] r[127] r[20], .add r[101] r[128] r[20],
   .add r[102] r[129] r[20], .add r[103] r[130] r[20], .add r[104] r[21] r[20]]

def ptrOps : Ops :=
  [.const r[105] 0, .const r[106] 0, .const r[107] 0,
   .add r[108] r[131] r[105], .add r[109] r[132] r[105], .add r[110] r[133] r[105],
   .add r[111] r[126] r[120]]

def scheduleText : Text := .seq (block dimOps) (block ptrOps)

def firstOps : Ops :=
  [.const r[22] 258, .store r[22] r[120], .const r[22] 259, .store r[22] r[121],
   .const r[22] 260, .store r[22] r[122], .const r[22] 261, .store r[22] r[123]]

def lastOps : Ops :=
  [.const r[22] 262, .store r[22] r[124], .const r[22] 263, .store r[22] r[125],
   .const r[22] 264, .store r[22] r[126]]

def headerText : Text := .seq (block firstOps) (block lastOps)

def text : Text := .seq sideText (.seq scheduleText headerText)

def code (pc : ℕ) : Program := fragment ctl (lowered text) pc

def program (pc : ℕ) (Z : Program) : Program :=
  code pc ++ RecoverRows.program (pc+38) Z

def ticks (n : ℕ) := (2 + (1 + (exponent n * 6 + 3))) + (13 + 14)

def writes : Finset ℕ := Setup.loopWrites ∪ rg 100 12 ∪ rg 258 7

theorem mem_writes {i : ℕ} : i ∈ writes ↔
    ((i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 256) ∨ (100 ≤ i ∧ i < 112)) ∨
      (258 ≤ i ∧ i < 265) := by
  simp only [writes, Setup.loopWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, mem_rg]

theorem clean : coinFree (lowered text) = true := rfl
theorem size : (lowered text).size = 38 := rfl

theorem length (pc : ℕ) : (code pc).length = 38 := by
  rw [code, LinftySVP.Algorithm.Structured.fragment_length, size]

theorem program_length (pc : ℕ) (Z : Program) :
    (program pc Z).length = 1070 + 16 * Z.length := by
  rw [program, List.length_append, length, RecoverRows.program_length]
  omega

theorem tick_count (n : ℕ) : ticks n = 33 + 6 * (n / 10) := by
  unfold ticks CVP.Parameters.block
  omega

/-- Counts remain independent of the address bound at zero stride. -/
def ceiling (p : Bank) (n a b c d : ℕ) :=
  max (p.free+n) (max (max a b) (max c d))

def window (p : Bank) (n a b c d : ℕ) : Window :=
  ⟨258, ceiling p n a b c d, n, by decide⟩

theorem Ports.keep {p : Bank} {n a b c d : ℕ} {m u : Memory}
    (h : Ports p n a b c d m) (fr : SameOutside writes m u) : Ports p n a b c d u := by
  cases h
  constructor <;> rw [fr _ (by rw [mem_writes]; decide)] <;> assumption

#print axioms text
#print axioms code
#print axioms program
#print axioms ticks
#print axioms writes
#print axioms window
#print axioms program_length

end CVPRelease.RectSetup
