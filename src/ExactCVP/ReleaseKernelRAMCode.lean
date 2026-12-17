import ExactCVP.ReleaseNetTape
import ExactCVP.ReleasePivot
import ExactCVP.ReleaseMatVec
import RSA.RAM.Lib.Scalar.Bezout

/-!
# Fixed RAM text for the retained kernel change

The scan is descending. On every positive read it replaces both the index
and the first Bézout argument. The sentinel index n cannot match a row and
its dummy first argument 1 passes the gcd test even at modulus 1.
-/

namespace CVPRelease.KernelRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

open RSA.Machine.Primitives (coinFree)

/-- Only 227 crosses the scalar call as a live temporary outside the scratch bank. -/
def setup : Ops :=
  [.const ⟨23, by decide⟩ 1,
   .const ⟨20, by decide⟩ 1,
   .mul ⟨21, by decide⟩ ⟨221, by decide⟩ ⟨23, by decide⟩,
   .mul ⟨22, by decide⟩ ⟨210, by decide⟩ ⟨23, by decide⟩,
   .mul ⟨227, by decide⟩ ⟨210, by decide⟩ ⟨23, by decide⟩]

def probe : Ops :=
  [.sub ⟨22, by decide⟩ ⟨22, by decide⟩ ⟨23, by decide⟩,
   .add ⟨24, by decide⟩ ⟨225, by decide⟩ ⟨22, by decide⟩,
   .load ⟨24, by decide⟩ ⟨24, by decide⟩]

def remember : Ops :=
  [.mul ⟨227, by decide⟩ ⟨22, by decide⟩ ⟨23, by decide⟩,
   .mul ⟨20, by decide⟩ ⟨24, by decide⟩ ⟨23, by decide⟩]

def save : Text := .ifPos ⟨24, by decide⟩ (block remember) .skip
def scanBody : Text := .seq (block probe) save
def scan : Text := .seq (block setup) (.whilePos ⟨22, by decide⟩ scanBody)

/-- For positive gcd g, n times the Euclidean quotient 1/g is either n or zero. -/
def testOps : Ops :=
  [.const ⟨45, by decide⟩ 1,
   .ediv ⟨46, by decide⟩ ⟨45, by decide⟩ ⟨33, by decide⟩,
   .mul ⟨46, by decide⟩ ⟨210, by decide⟩ ⟨46, by decide⟩]

def select : Text := .seq scan (.seq Scalar.bezCore (block testOps))

def flatInit : Ops := [.mul ⟨46, by decide⟩ ⟨210, by decide⟩ ⟨210, by decide⟩]

/-- Flat countdown and row-major quotient and remainder. -/
def unpack : Ops :=
  [.sub ⟨46, by decide⟩ ⟨46, by decide⟩ ⟨45, by decide⟩,
   .ediv ⟨47, by decide⟩ ⟨46, by decide⟩ ⟨210, by decide⟩,
   .emod ⟨48, by decide⟩ ⟨46, by decide⟩ ⟨210, by decide⟩]

def compareOps : Ops :=
  [.sub ⟨50, by decide⟩ ⟨47, by decide⟩ ⟨227, by decide⟩,
   .mul ⟨50, by decide⟩ ⟨50, by decide⟩ ⟨50, by decide⟩,
   .sub ⟨51, by decide⟩ ⟨47, by decide⟩ ⟨48, by decide⟩,
   .mul ⟨51, by decide⟩ ⟨51, by decide⟩ ⟨51, by decide⟩]

def residueOps : Ops :=
  [.add ⟨49, by decide⟩ ⟨225, by decide⟩ ⟨48, by decide⟩,
   .load ⟨49, by decide⟩ ⟨49, by decide⟩]

def reduceOps : Ops :=
  [.const ⟨52, by decide⟩ 0,
   .sub ⟨49, by decide⟩ ⟨52, by decide⟩ ⟨49, by decide⟩,
   .mul ⟨49, by decide⟩ ⟨49, by decide⟩ ⟨34, by decide⟩,
   .emod ⟨49, by decide⟩ ⟨49, by decide⟩ ⟨221, by decide⟩]

/-- Test row equality first, then the diagonal. The only reload of a
residue in this loop is on the off-diagonal part of the selected row. -/
def entry : Text :=
  .ifPos ⟨50, by decide⟩
    (.ifPos ⟨51, by decide⟩ (.atom (.const ⟨49, by decide⟩ 0))
      (.atom (.const ⟨49, by decide⟩ 1)))
    (.ifPos ⟨51, by decide⟩ (.seq (block residueOps) (block reduceOps))
      (.atom (.mul ⟨49, by decide⟩ ⟨221, by decide⟩ ⟨45, by decide⟩)))

def putOps : Ops :=
  [.add ⟨53, by decide⟩ ⟨226, by decide⟩ ⟨46, by decide⟩,
   .store ⟨53, by decide⟩ ⟨49, by decide⟩]

def cell : Text := .seq (block unpack) (.seq (block compareOps) (.seq entry (block putOps)))
def fill : Text := .seq (block flatInit) (.whilePos ⟨46, by decide⟩ cell)

def accept : Text := .seq fill (.atom (.const ⟨227, by decide⟩ 1))
def reject : Text := .atom (.const ⟨227, by decide⟩ 0)
def dispatch : Text := .ifPos ⟨46, by decide⟩ accept reject
def code : Text := .seq select dispatch

def program (pc : ℕ) : LinftySVP.Algorithm.Program := fragment ctl (lowered code) pc

theorem deterministic : coinFree (lowered code) = true := by decide +kernel
theorem code_size : (lowered code).size = 97 := by decide +kernel
theorem program_length (pc : ℕ) : (program pc).length = (lowered code).size :=
  fragment_length ..

def scanTicks (n : ℕ) := 5 + (n * (6+3) + 3)
def selectTicks (n b : ℕ) := scanTicks n + ((22 + 30*b) + 3)
def fillTicks (n : ℕ) := 1 + (n*n * (21+3) + 3)
def ticks (n b : ℕ) := selectTicks n b + (1 + (fillTicks n + 1))
def width (b : ℕ) := 3*b + 2

theorem ticks_eq (n b : ℕ) : ticks n b = 24*n*n + 9*n + 30*b + 39 := by
  unfold ticks selectTicks scanTicks fillTicks
  ring

#print axioms Scalar.bezCore
#print axioms scan
#print axioms select
#print axioms entry
#print axioms fill
#print axioms dispatch
#print axioms code
#print axioms program
#print axioms ticks
#print axioms width
#print axioms deterministic

end CVPRelease.KernelRAM

