import ExactCVP.ReleaseBasisGrid
import ExactCVP.ReleaseDenomRAM
import ExactCVP.ReleaseTwiceCoeff

/-! # Rebuild the score inputs after a change of basis

The two copies use disjoint high ranges and share the same descending loop.
Only their lengths and pointers change. DenomRAM receives the first numerator
as its source. We reserve the zero vector without writing to it.
-/

namespace CVPRelease.CanonRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g f p d k : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A B : Basis m n} {t : Fin m → ℚ}
    {s u v z : Memory} {W : Window}

/-- First word of the integer matrix, past both dimensions and all pairs. -/
def score (f m n : ℕ) := f + Input.fieldCount m n
def target (f m n : ℕ) := score f m n + m*n
def zeros (f m n : ℕ) := target f m n + m
def nextFree (f m n : ℕ) := zeros f m n + m

theorem score_eq (f m n : ℕ) : score f m n = f+2+2*(m*n+m) := by
  unfold score Input.fieldCount
  omega

theorem zeros_eq (f m n : ℕ) : zeros f m n = score f m n + (m*n+m) :=
  Nat.add_assoc ..

/-- The extra width includes a saved grid seed. No part of this budget
is supplied as machine data. -/
def width (m n w : ℕ) := (m*n+m)*w + GridRAM.exponent m n w + 1
def window (f m n w : ℕ) : Window := ⟨258, nextFree f m n + n, width m n w, by decide⟩

def initOps : Ops :=
  [.mul r[205] r[230] r[231], .const r[206] 2,
   .add r[203] r[205] r[205], .add r[203] r[203] r[206],
   .add r[200] r[203] r[255], .add r[201] r[234] r[255], .add r[202] r[239] r[255]]

def copyOps : Ops :=
  [.sub r[200] r[200] r[254], .add r[20] r[201] r[200],
   .load r[20] r[20], .add r[22] r[202] r[200], .store r[22] r[20]]

def vectorOps : Ops :=
  [.add r[200] r[230] r[230], .add r[201] r[250] r[203], .add r[202] r[239] r[203]]

/-- Keep the seed and the three grid descriptors that overlap the kernel. -/
def saveOps : Ops :=
  [.add r[216] r[21] r[255], .add r[217] r[210] r[255],
   .add r[218] r[211] r[255], .add r[219] r[212] r[255]]

def argsOps : Ops :=
  [.add r[210] r[205] r[230], .add r[211] r[239] r[206],
   .add r[212] r[230] r[230], .add r[212] r[202] r[212]]

def outOps : Ops :=
  [.add r[221] r[212] r[255], .add r[222] r[212] r[205],
   .add r[223] r[222] r[230], .add r[224] r[223] r[230]]

def restoreOps : Ops :=
  [.add r[21] r[216] r[255], .add r[210] r[217] r[255],
   .add r[211] r[218] r[255], .add r[212] r[219] r[255]]

def loopText : Text := .whilePos r[200] (block copyOps)
def basisText : Text := .seq (block initOps) loopText
def vectorText : Text := .seq (block vectorOps) loopText
def copyText : Text := .seq basisText vectorText
def setupText : Text := .seq (block saveOps) (block argsOps)
def finishText : Text := .seq (block outOps) (block restoreOps)
def callText : Text := .seq setupText (.seq DenomRAM.denomText finishText)
def text : Text := .seq copyText callText
def program (pc : ℕ) := fragment ctl (lowered text) pc

def loopWrites (d l : ℕ) : Finset ℕ := {20,22,200,256} ∪ rg d l
def copyWrites (f m n : ℕ) : Finset ℕ :=
  {20,22,200,201,202,203,205,206,256} ∪ rg f (Input.fieldCount m n)
def saved : Finset ℕ := {21,210,211,212}
def slots : Finset ℕ := {216,217,218,219}
def outputs : Finset ℕ := {221,222,223,224}
def writes (f m n : ℕ) : Finset ℕ :=
  copyWrites f m n ∪ (saved ∪ slots ∪ outputs ∪ DenomRAM.writes (score f m n) (m*n+m))

def loopTicks (l : ℕ) := l*(5+3)+3
def copyTicks (m n : ℕ) := (7+loopTicks (QueryRAM.count m n)) + (3+loopTicks (2*m))
def ticks (m n : ℕ) := copyTicks m n + (8 + (DenomRAM.ticks (m*n+m) + 8))

theorem rate (m n : ℕ) : ticks m n = 38*(m*n+m)+58 := by
  unfold ticks copyTicks loopTicks QueryRAM.count
  rw [DenomRAM.ticks_eq]
  omega

theorem size : (lowered text).size = 76 := rfl
theorem length (pc : ℕ) : (program pc).length = 76 := by
  rw [program, fragment_length, size]
theorem deterministic : RSA.Machine.Primitives.coinFree (lowered text) = true := rfl

#print axioms initOps
#print axioms copyOps
#print axioms vectorOps
#print axioms saveOps
#print axioms argsOps
#print axioms outOps
#print axioms restoreOps
#print axioms text
#print axioms program
#print axioms size
#print axioms rate
#print axioms deterministic

end CVPRelease.CanonRows
