import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseCleanList
import ExactCVP.ReleaseBudgetGate

/-!
# Fixed returning text for closed-margin selection

The read-only registers are 211 (stride), 214 (coefficient base), 215
(row count), 216 (score base), 217 (ID base), 218 (output base), and
200 through 204 (a, d, e, signed numerator, denominator). Register 41
returns the logical length. ID and payload addresses refer to distinct
regions. The caller need not initialize any cell of either region.
-/

namespace CVPRelease.TrimRAM
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

structure Params where
  a : ℕ
  d : ℕ
  e : ℤ
  b : ℤ
  q : ℤ
  scores : ℕ
  ids : ℕ

def Params.exp (c : Params) := c.a + 18*c.d
def Params.rhs (c : Params) := c.e*c.e*c.b

def minimumText : Text := .ifPos r[215] ScoreRAM.minText (block [.const r[220] 0])

def powerInit : Ops :=
  [.const r[20] 1, .const r[22] 1, .const r[21] 18,
   .mul r[21] r[21] r[201], .add r[21] r[21] r[200]]

def powerText : Text := .seq (block powerInit) BudgetGate.powerLoop

def startOps : Ops :=
  [.mul r[40] r[215] r[20], .const r[41] 0,
   .mul r[42] r[202] r[202], .mul r[42] r[42] r[203]]

/-- The test is positive exactly for a nonnegative integral slack.
The scratch pointer in 45 is computed even on a rejection. -/
def readOps : Ops :=
  [.sub r[43] r[215] r[40], .add r[44] r[216] r[43],
   .load r[44] r[44], .sub r[44] r[44] r[220], .mul r[44] r[44] r[204],
   .sub r[44] r[42] r[44], .add r[44] r[44] r[20],
   .add r[45] r[217] r[41], .sub r[40] r[40] r[20]]

def emitOps : Ops := [.store r[45] r[43], .add r[41] r[41] r[20]]

def emitText : Text := .ifPos r[44] (block emitOps) .skip
def scanBody : Text := .seq (block readOps) emitText
def scanText : Text := .seq (block startOps) (.whilePos r[40] scanBody)

/-- Compare the actual number of survivors, with no assumed size cap. -/
def cutText : Text :=
  .seq (block [.sub r[46] r[41] r[22]]) (.ifPos r[46] (block [.const r[41] 0]) .skip)

def indexText : Text :=
  .seq minimumText (.seq powerText (.seq scanText cutText))

/-- A flat countdown. The division is only reached for a positive stride. -/
def copyInit : Ops := [.mul r[50] r[41] r[211], .mul r[51] r[50] r[20]]

def decodeOps : Ops :=
  [.sub r[52] r[50] r[51], .ediv r[53] r[52] r[211],
   .mul r[54] r[53] r[211], .sub r[54] r[52] r[54],
   .add r[53] r[217] r[53], .load r[53] r[53]]

def copyOps : Ops :=
  [.mul r[53] r[53] r[211], .add r[53] r[214] r[53],
   .add r[53] r[53] r[54], .load r[53] r[53],
   .add r[52] r[218] r[52], .sub r[51] r[51] r[20], .store r[52] r[53]]

def copyBody : Text := .seq (block decodeOps) (block copyOps)
def gatherText : Text := .seq (block copyInit) (.whilePos r[51] copyBody)
def trimText : Text := .seq indexText gatherText
def trimProgram (pc : ℕ) : LinftySVP.Algorithm.Program := fragment ctl (lowered trimText) pc

def minTicks (u : ℕ) := if 0 < u then 1 + ScoreRAM.minTicks u else 4
def powerTicks (c : Params) := 5 + (c.exp * 5 + 3)
def scanTicks (u : ℕ) := 4 + (u * (12 + 3) + 3)
def cutTicks (c : Params) (v : ℕ) := 1 + if v ≤ 2^c.exp then 3 else 2
def indexTicks (c : Params) (u v : ℕ) :=
  minTicks u + (powerTicks c + (scanTicks u + cutTicks c v))
def gatherTicks (v n : ℕ) := 2 + (v*n * (13 + 3) + 3)

theorem clean : coinFree (lowered trimText) = true := rfl
theorem size : (lowered trimText).size = 83 := rfl

#print axioms indexText
#print axioms trimText
#print axioms trimProgram
#print axioms clean

end CVPRelease.TrimRAM
