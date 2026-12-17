import ExactCVP.ReleaseLabelMaterial

/-!
# Signed array code for the other list

There is one reusable vector at the address supplied in cell 215. The first
coordinate loop fills it. The second loop corrects the image in place.
The choice of operation and all register numbers are fixed in the text.
-/

namespace CVPRelease.OtherRows

open LinftySVP.Algorithm (Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives (coinFree)
open LabelMaterial (fetch down locate)

/-- The two instances of the same descending coordinate loop. -/
inductive Pass where
  | liftRow
  | correct

namespace Pass

def value : Pass → ℤ → ℤ → ℤ
  | .liftRow, a, b => 2*a+b
  | .correct, a, b => a-2*b

def left : Pass → Fin 256
  | .liftRow => ⟨234, by decide⟩
  | .correct => ⟨214, by decide⟩

def right : Pass → Fin 256
  | .liftRow => ⟨223, by decide⟩
  | .correct => ⟨218, by decide⟩

def dest : Pass → Fin 256
  | .liftRow => ⟨213, by decide⟩
  | .correct => ⟨214, by decide⟩

def dim : Pass → Fin 256
  | .liftRow => ⟨211, by decide⟩
  | .correct => ⟨210, by decide⟩

def arithmetic : Pass → Ops
  | .liftRow =>
    [.add ⟨235, by decide⟩ ⟨235, by decide⟩ ⟨235, by decide⟩,
     .add ⟨235, by decide⟩ ⟨235, by decide⟩ ⟨236, by decide⟩]
  | .correct =>
    [.add ⟨236, by decide⟩ ⟨236, by decide⟩ ⟨236, by decide⟩,
     .sub ⟨235, by decide⟩ ⟨235, by decide⟩ ⟨236, by decide⟩]

/-- Register 237 receives the effective address, preserving the signed value. -/
def store (p : Pass) : Ops :=
  [.add ⟨237, by decide⟩ p.dest ⟨238, by decide⟩,
   .store ⟨237, by decide⟩ ⟨235, by decide⟩]

def column (p : Pass) : Text :=
  .seq (block down)
    (.seq (block (fetch ⟨235, by decide⟩ p.left ⟨238, by decide⟩))
    (.seq (block (fetch ⟨236, by decide⟩ p.right ⟨238, by decide⟩))
    (.seq (block p.arithmetic) (block p.store))))

def start (p : Pass) : Ops := [.mul ⟨238, by decide⟩ p.dim ⟨231, by decide⟩]

def text (p : Pass) : Text :=
  .seq (block p.start) (.whilePos ⟨238, by decide⟩ p.column)

def ticks (d : ℕ) := 1 + (d*(9+3)+3)

end Pass

/-- Initialize the outer countdown, the unscaled MatVec vector and its enable bit. -/
def setup : Ops :=
  [.const ⟨231, by decide⟩ 1,
   .mul ⟨232, by decide⟩ ⟨220, by decide⟩ ⟨231, by decide⟩,
   .mul ⟨213, by decide⟩ ⟨215, by decide⟩ ⟨231, by decide⟩,
   .const ⟨216, by decide⟩ 1]

def advance : Ops :=
  [.sub ⟨233, by decide⟩ ⟨220, by decide⟩ ⟨232, by decide⟩,
   .sub ⟨232, by decide⟩ ⟨232, by decide⟩ ⟨231, by decide⟩]

def liftText : Text :=
  .seq (block (locate ⟨234, by decide⟩ ⟨217, by decide⟩ ⟨233, by decide⟩ ⟨211, by decide⟩))
    Pass.liftRow.text

def imageText : Text :=
  .seq (block (locate ⟨214, by decide⟩ ⟨219, by decide⟩ ⟨233, by decide⟩ ⟨210, by decide⟩))
    MatVec.imageText

def rowText : Text := .seq liftText (.seq imageText Pass.correct.text)

/-- Closed returning program with no dimension, multiplicity or payload parameters. -/
def rowsText : Text :=
  .seq (block setup) (.whilePos ⟨232, by decide⟩ (.seq (block advance) rowText))

def rowsProgram (pc : ℕ) : Program := fragment ctl (lowered rowsText) pc

def rowTicks (m n : ℕ) := 2 + Pass.ticks n + ((2 + MatVec.ticks m n) + Pass.ticks m)

def ticks (v m n : ℕ) := 4 + (v*(2 + rowTicks m n + 3) + 3)

theorem rate (v m n : ℕ) : ticks v m n = 7 + v*(25 + 12*n + m*(10*n+27)) := by
  unfold ticks rowTicks Pass.ticks
  rw [(MatVec.rate m n).1]
  ring

theorem clean : coinFree (lowered rowsText) = true := rfl
theorem size : (lowered rowsText).size = 76 := rfl

theorem length (pc : ℕ) : (rowsProgram pc).length = 76 := by
  rw [rowsProgram, LinftySVP.Algorithm.Structured.fragment_length, size]

#print axioms rowsText
#print axioms rowsProgram
#print axioms ticks
#print axioms clean
#print axioms rate

end CVPRelease.OtherRows
