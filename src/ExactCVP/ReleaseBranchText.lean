import ExactCVP.ReleaseRegimeCode
import ExactCVP.ReleaseSetupCounters
import RSA.RAM.Lib.Build.Trace

/-!
# Physical rank test

The only input cells are 200 and 201. On the positive path the counter
consumes 20, leaving the binary length in 21. Cells 31 through 37 then
hold the reusable parameters. The five left sides go in 40 through 44.
The compiler owns 256.
-/

namespace CVPRelease.Branch

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot labels cold)
open Regime (logarithm pad height)

/-- The zero path never forms a predecessor. -/
def seedOps : Ops :=
  [.add r[20] r[200] r[200], .const r[22] 1, .sub r[20] r[20] r[22]]

/-- Copy the length, then compute the positive ceiling using one division. -/
def padOps : Ops :=
  [.const r[23] 0, .add r[31] r[21] r[23], .const r[23] 1,
   .sub r[32] r[200] r[23], .ediv r[32] r[32] r[31], .add r[32] r[32] r[23]]

def heightOps : Ops :=
  [.mul r[33] r[31] r[31], .mul r[33] r[33] r[33],
   .const r[23] 24, .mul r[33] r[23] r[33]]

def divisionOps : Ops :=
  [.ediv r[34] r[200] r[201], .const r[23] 100000,
   .ediv r[35] r[34] r[23], .ediv r[36] r[35] r[23],
   .const r[23] 10, .ediv r[37] r[200] r[23]]

/-- Initialize the flag and build both height-dependent thresholds in full. -/
def limitOps : Ops :=
  [.const r[30] 1, .const r[40] 4, .const r[41] 28, .const r[42] 8,
   .add r[43] r[33] r[30], .mul r[43] r[42] r[43],
   .add r[44] r[33] r[33], .add r[44] r[44] r[30],
   .mul r[44] r[44] r[33], .add r[44] r[44] r[40]]

def clearFlag : Text := .atom (.const r[30] 0)

/-- A strictly positive signed difference witnesses failure of the weak inequality. -/
def requireLE (a b : Fin 256) : Text :=
  .seq (.atom (.sub r[50] a b)) (.ifPos r[50] clearFlag .skip)

def checks : Text :=
  .seq (requireLE r[40] r[200])
   (.seq (requireLE r[41] r[31])
    (.seq (requireLE r[42] r[32])
     (.seq (requireLE r[43] r[36]) (requireLE r[44] r[32]))))

def parametersText : Text :=
  .seq (block seedOps) (.seq Setup.sizeText
    (.seq (block padOps) (.seq (block heightOps) (block divisionOps))))

def positiveText : Text :=
  .seq parametersText (.seq (block limitOps) checks)

/-- Fixed, returning decision procedure. No schedule or rank specializes the code. -/
def branchText : Text := .ifPos r[200] positiveText clearFlag

/-- Both continuations are in the same live program as the decision procedure. -/
def routeText (yes no : Text) : Text :=
  .seq branchText (.ifPos r[30] yes no)

def writes : Finset ℕ := rg 20 40 ∪ {256}

/-- The only cells the comparison sequence can write. -/
def checkWrites : Finset ℕ := {30, 50, 256}

structure Values (c : Schedule) (n : ℕ) (m : Memory) : Prop where
  log : m 31 = (logarithm n : ℤ)
  padding : m 32 = (pad n : ℤ)
  level : m 33 = (height n : ℤ)
  hotSize : m 34 = (hot c n : ℤ)
  labelCount : m 35 = (labels c n : ℤ)
  coldSize : m 36 = (cold c n : ℤ)
  blockSize : m 37 = (CVP.Parameters.block n : ℤ)

/-- Positive ranks retain all parameters even on rejection. -/
structure Result (c : Schedule) (n : ℕ) (m : Memory) : Prop where
  flag : m 30 = ((Regime.main c n).toNat : ℤ)
  positive : 0 < n → Values c n m

/-- The budget counts all branches, including compiler transfers. -/
def ticks (n : ℕ) := 7 * ScalarBounds.bits n + 61

/-- Magnitude bits, including room for a signed comparison difference. -/
def width (n q : ℕ) := 8 * ScalarBounds.bits n + ScalarBounds.bits q + 32

theorem ticks_eq (n : ℕ) : ticks n = 7 * n.size + 61 := by
  rw [ticks, ScalarBounds.bits_eq_size]

theorem width_eq (n q : ℕ) : width n q = 8 * n.size + q.size + 32 := by
  rw [width, ScalarBounds.bits_eq_size, ScalarBounds.bits_eq_size]

theorem code_size : (lowered branchText).size = 68 := by decide

theorem clean : coinFree (lowered branchText) = true := by decide

#print axioms branchText
#print axioms routeText
#print axioms clean

end CVPRelease.Branch
