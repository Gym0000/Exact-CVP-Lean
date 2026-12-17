import ExactCVP.ReleaseRouteKeysRAMMemory

/-!
# Fixed text for one complete level

Registers 60 through 66 hold the countdown, n, w, (w+1)*n, the shift
multiplier, one and the maximum path seen so far. Registers 67 through 73
are local arithmetic scratch. The callee headers occupy 210 through 215.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteKeysRAM

def dimensions : Ops :=
  [.const r[65] 1, .const r[61] 15, .mul r[61] r[61] r[100], .add r[61] r[61] r[101],
   .const r[62] 2, .add r[62] r[102] r[62], .const r[67] 3, .ediv r[62] r[62] r[67],
   .add r[62] r[65] r[62]]

def initArgs : Ops :=
  [.add r[63] r[62] r[65], .mul r[63] r[63] r[61], .mul r[20] r[63] r[65],
   .mul r[60] r[103] r[65], .const r[66] 0]

def savePower : Ops := [.mul r[64] r[21] r[65]]

def setup : Text := .seq (block dimensions)
  (.seq (block initArgs) (.seq Setup.powText (block savePower)))

def openKey : Ops :=
  [.sub r[60] r[60] r[65], .mul r[210] r[100] r[65], .mul r[211] r[101] r[65],
   .mul r[212] r[102] r[65], .mul r[213] r[60] r[61], .add r[213] r[104] r[213],
   .mul r[214] r[105] r[65], .mul r[215] r[107] r[65]]

def openPack : Ops :=
  [.mul r[210] r[107] r[65], .const r[211] 1, .mul r[212] r[61] r[65],
   .mul r[213] r[62] r[65], .add r[214] r[108] r[60]]

/-- Load the full natural path, retaining it in 67 until both digits are extracted. -/
def readPath : Ops :=
  [.add r[67] r[106] r[60], .load r[67] r[67], .sub r[68] r[67] r[66]]

def copyPath : Ops := [.const r[66] 0, .add r[66] r[67] r[66]]
def updateMax : Text := .ifPos r[68] (block copyPath) .skip

def readPacked : Ops := [.add r[69] r[108] r[60], .load r[70] r[69]]

def combine : Ops :=
  [.const r[71] 2, .ediv r[72] r[67] r[71], .emod r[73] r[67] r[71],
   .mul r[72] r[64] r[72], .add r[70] r[70] r[72], .add r[68] r[109] r[60]]

def put : Ops := [.store r[69] r[70], .store r[68] r[73]]

def emit : Text := .seq (block readPacked) (.seq (block combine) (block put))

def merge : Text := .seq (block readPath) (.seq updateMax emit)

def pack : Text := .seq (block openPack) PackRows.packRows
def residues : Text := .seq (block openKey) KeyRow.text
def row : Text := .seq residues (.seq pack merge)
def loop : Text := .whilePos r[60] row

/-- Measure the largest path. Return the count and bit width for radix,
and install the side pointer for both chronological callers. -/
def returnOps : Ops :=
  [.mul r[200] r[108] r[65], .mul r[202] r[103] r[65], .const r[203] 1,
   .add r[206] r[63] r[21], .mul r[208] r[109] r[65]]

def finish : Text := .seq (block [.mul r[20] r[66] r[65]])
  (.seq Setup.sizeText (block returnOps))

def text : Text := .seq setup (.seq loop finish)
def code (pc : ℕ) : LinftySVP.Algorithm.Program := fragment ctl (lowered text) pc

theorem clean : coinFree (lowered text) = true := rfl
theorem text_size : (lowered text).size = 195 := rfl
theorem code_length (pc : ℕ) : (code pc).length = 195 := by
  rw [code,LinftySVP.Algorithm.Structured.fragment_length,text_size]

def setupTicks (b : ℕ) := 9 + (5 + ((1 + (b*6+3)) + 1))
def rowTicks (d m j : ℕ) :=
  (8 + Clock.keyTicks d m j) + ((5 + PackRows.packTicks 1 (15*d+m) (RouteKey.residueBits j)) +
    (3 + (3 + (2 + (6+2)))))
def finishTicks (l : ℕ) := 1 + ((1 + (l*7+3)) + 5)
def ticks (u d m j l : ℕ) :=
  setupTicks (PackRows.keyBits (RouteKey.residueBits j) (15*d+m)) +
    ((u*(rowTicks d m j+3)+3) + finishTicks l)

namespace Table

variable (a : Table)

abbrev priceRow := rowTicks a.d a.m a.j
abbrev clock := ticks a.u a.d a.m a.j a.pathBits

theorem row_formula : a.priceRow = Clock.keyTicks a.d a.m a.j + 9*a.n + 6*a.w + 57 := by
  rw [priceRow,rowTicks,(PackRows.pack_rate ..).1]
  unfold n w
  ring

theorem clock_formula :
    a.clock = 32 + 6*a.b + 7*a.pathBits + a.u*(a.priceRow+3) := by
  change setupTicks a.b + ((a.u*(a.priceRow+3)+3) + finishTicks a.pathBits) = _
  unfold setupTicks finishTicks
  ring

end Table

#print axioms text
#print axioms code
#print axioms rowTicks
#print axioms ticks

end CVPRelease.RouteKeysRAM
