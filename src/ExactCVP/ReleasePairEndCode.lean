import ExactCVP.ReleaseOrientRelease
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseHotSetup
import ExactCVP.ReleaseFlagStage

/-!
# From the second list return to the orientation image

The two lists and the shift are resident. The scorer still refers to the
original instance. Only the two schedule parameters enter the image as data.
The nested order code borrows 257, so the wrapper pushes that one signed
word at the old frontier and recovers it using the returned argument bank.
-/
namespace CVPRelease.PairEnd

open LinftySVP.Algorithm (Memory State Program bits)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open CVP.Parameters (Schedule)
open OrientFork (Request)
open OrderFrame (image)

variable {m n : ℕ}

/-- These are all the required low words on the physical right-list return. -/
structure Ports (r : Request m n) (u : Memory) : Prop where
  rows : u 241 = (m : ℤ)
  cols : u 240 = (n : ℤ)
  matrix : u 221 = (r.matrix : ℤ)
  target : u 222 = (r.target : ℤ)
  shift : u 158 = (r.shift : ℤ)
  left : u 159 = (r.x : ℤ)
  countX : u 157 = (r.u : ℤ)
  right : u 218 = (r.y : ℤ)
  countY : u 41 = (r.v : ℤ)
  free : u 248 = (r.F : ℤ)

/-- The two counts are independent, even for rank zero. Read-only
intervals may overlap, and an empty interval may start exactly at F. -/
structure Entry (r : Request m n) (u : Memory) : Prop where
  ports : Ports r u
  layout : DenseFeed.Layout (OrientLink.data r)
  arrays : DenseFeed.Arrays (OrientLink.data r) u
  clean : Guest.Clean r.F u

def links : List Transfers.Link :=
  [(r[120],r[241]), (r[121],r[240]), (r[124],r[157]), (r[125],r[41]),
   (r[126],r[159]), (r[127],r[218]), (r[128],r[158]), (r[129],r[248]),
   (r[130],r[221]), (r[131],r[222])]

def parameters (c : Schedule) : Ops := [.const r[122] c.q, .const r[123] c.h]
def ops (c : Schedule) : Ops := Transfers.ops links ++ parameters c
def handoff (c : Schedule) : Text := block (ops c)
def writes : Finset ℕ := insert 20 (Finset.Ico 120 132)

def pushOps : Ops :=
  [.const r[20] 257, .load r[21] r[20], .store r[129] r[21],
   .const r[20] 1, .add r[129] r[129] r[20]]

def popOps : Ops :=
  [.const r[20] 1, .sub r[129] r[129] r[20], .load r[21] r[129],
   .const r[20] 257, .store r[20] r[21]]

def push : Text := block pushOps
def pop : Text := block popOps
def cells (i : ℕ) : Finset ℕ := {20,21,129,i}

/-- The lists, tag and original scorer are passed by reference. -/
def nested (r : Request m n) : Request m n := { r with F := r.F+1 }

def program (pc : ℕ) (c : Schedule) (Z : Program) : Program :=
  image (ops c) ++ (image pushOps ++ (OrientLink.program (pc+18) Z ++ image popOps))

theorem literal (pc : ℕ) (c : Schedule) :
    ScheduleRAM.code (handoff c) pc =
    [.const 20 0, .add 120 241 20, .add 121 240 20,
     .add 124 157 20, .add 125 41 20, .add 126 159 20, .add 127 218 20,
     .add 128 158 20, .add 129 248 20, .add 130 221 20, .add 131 222 20,
     .const 122 c.q, .const 123 c.h] := rfl

theorem transfer_length (c : Schedule) : (image (ops c)).length = 13 := rfl

theorem length (pc : ℕ) (c : Schedule) (Z : Program) :
    (program pc c Z).length = 7070 + 32*Z.length := by
  simp only [program, List.length_append, transfer_length, OrientLink.length,
    show (image pushOps).length = 5 from rfl, show (image popOps).length = 5 from rfl]
  omega

theorem placement {P Z : Program} {c : Schedule} {pc : ℕ}
    (here : Guest.Placed P pc (program pc c Z)) :
    Guest.Placed P pc (ScheduleRAM.code (handoff c) pc) ∧
    Guest.Placed P (pc+13) (image pushOps) ∧
    Guest.Placed P (pc+18) (OrientLink.program (pc+18) Z) ∧
    Guest.Placed P (pc+18+(7047+32*Z.length)) (image popOps) := by
  unfold program at here
  have a := Compile.placed_right here
  rw [transfer_length] at a
  have b := Compile.placed_right a
  rw [show (image pushOps).length = 5 from rfl] at b
  have d := Compile.placed_right b
  rw [OrientLink.length] at d
  rw [ScheduleRAM.code, handoff, OrderFrame.fixed]
  exact ⟨Compile.placed_left here, Compile.placed_left a, Compile.placed_left b, d⟩

#print axioms links
#print axioms parameters
#print axioms ops
#print axioms handoff
#print axioms push
#print axioms pop
#print axioms program
#print axioms literal
#print axioms length
#print axioms placement

end CVPRelease.PairEnd
