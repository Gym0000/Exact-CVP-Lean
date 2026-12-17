import ExactCVP.ReleaseCleanSetupLayout

/-! # Calling convention and fixed instruction streams -/

namespace CVPRelease.CleanSetup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Scaled Phase phase_run)
open CleanList (representatives)

/-- Raw register bank. The source and count are already in CorrBatch return registers. -/
structure Args (D : Descriptor) (u m n : ℕ) (v : Mem) : Prop where
  rows : v 120 = (m : ℤ)
  cols : v 121 = (n : ℤ)
  matrix : v 122 = (D.matrix : ℤ)
  target : v 123 = (D.target : ℤ)
  source : v 102 = (D.source : ℤ)
  count : v 107 = (u : ℤ)
  a : v 130 = (D.a : ℤ)
  d : v 131 = (D.d : ℤ)
  e : v 132 = D.e
  b : v 133 = D.b
  q : v 134 = D.q
  free : v 135 = (D.free : ℤ)

variable {m n : ℕ}

structure Input (D : Descriptor) (X : IntTable m n) (V : Fin m → ℤ)
    (xs : List (Coeff n)) (v : Mem) : Prop where
  args : Args D xs.length m n v
  matrix : Edge.TableAt v D.matrix X
  target : Edge.RowAt v D.target V
  source : Edge.TableAt v D.source xs.get

def loadOps : Ops :=
  [.const r[23] 1,
   .mul r[210] r[120] r[23], .mul r[211] r[121] r[23],
   .mul r[212] r[122] r[23], .mul r[213] r[123] r[23],
   .mul r[214] r[102] r[23], .mul r[215] r[107] r[23],
   .mul r[20] r[121] r[23]]

def scalarOps : Ops :=
  [.const r[23] 1, .mul r[240] r[130] r[23], .mul r[241] r[131] r[23],
   .mul r[242] r[132] r[23], .mul r[243] r[133] r[23], .mul r[244] r[134] r[23]]

/-- Register 21 contains the power just constructed. Three additions
skip the three sparse intervals. The counters never range over their contents. -/
def indexOps : Ops :=
  [.const r[23] 1, .mul r[230] r[135] r[23], .add r[216] r[230] r[107],
   .add r[231] r[216] r[107], .add r[232] r[231] r[21],
   .add r[233] r[232] r[21], .add r[234] r[233] r[21],
   .add r[235] r[234] r[107]]

/-- Reserve both dense capacities even on overflow and publish the end in 248. -/
def tailOps : Ops :=
  [.mul r[22] r[107] r[121], .add r[245] r[235] r[22],
   .add r[246] r[245] r[107], .add r[247] r[246] r[107], .add r[248] r[247] r[22]]

def setup : Text :=
  .seq (block loadOps) (.seq Setup.powText
    (.seq (block scalarOps) (.seq (block indexOps) (block tailOps))))

def exactText : Text := .seq setup CleanJoint.text
def exactProgram (pc : ℕ) : Prog := codeAt ctl (lowered exactText) pc

def setupTicks (n : ℕ) := 8 + ((1 + (n*6+3)) + (6 + (8+5)))

def loadRegs := rg 210 6 ∪ {20, 23}
def scalarRegs := rg 240 5 ∪ {23}
def indexRegs := rg 230 6 ∪ {23, 216}
def tailRegs := rg 245 4 ∪ {22}
def setupRegs := loadRegs ∪ (Setup.loopWrites ∪ (scalarRegs ∪ (indexRegs ∪ tailRegs)))

theorem setup_size : (lowered setup).size = 36 := rfl
theorem exact_size : (lowered exactText).size = 356 := rfl
theorem exact_clean : coinFree (lowered exactText) = true := rfl
theorem exact_length (pc : ℕ) : (exactProgram pc).length = 356 := by
  rw [exactProgram, LinftySVP.Algorithm.Structured.fragment_length, exact_size]

/-- The field replacing an excessively large exponent is obtained by halving
the count. A positive difference runs the body exactly once. -/
def sizeOps : Ops := [.const r[23] 1, .mul r[20] r[107] r[23]]
def testOps : Ops :=
  [.const r[22] 18, .mul r[22] r[131] r[22], .add r[22] r[130] r[22],
   .sub r[22] r[22] r[21]]
def limitOps : Ops :=
  [.const r[23] 1, .mul r[130] r[21] r[23], .const r[131] 0, .const r[22] 0]
def limitLoop : Text := .whilePos r[22] (block limitOps)
def limitText : Text :=
  .seq (block sizeOps) (.seq Setup.sizeText (.seq (block testOps) limitLoop))
def limitTicks (u : ℕ) := 2 + ((1 + (u.size*7+3)) + (4 + 10))
def limitRegs := rg 20 4 ∪ {130,131,256}

def text : Text := .seq limitText exactText
def program (pc : ℕ) : Prog := codeAt ctl (lowered text) pc

theorem limit_size : (lowered limitText).size = 25 := rfl
theorem size : (lowered text).size = 381 := rfl
theorem clean : coinFree (lowered text) = true := rfl
theorem program_length (pc : ℕ) : (program pc).length = 381 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, size]

#print axioms loadOps
#print axioms scalarOps
#print axioms indexOps
#print axioms tailOps
#print axioms setup
#print axioms exactText
#print axioms exactProgram
#print axioms limitText
#print axioms text
#print axioms program
#print axioms program_length

end CVPRelease.CleanSetup
