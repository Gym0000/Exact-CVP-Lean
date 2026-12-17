import ExactCVP.ReleaseSafeStartLoader

/-!
# A fixed physical copy with one raw back edge

The nonempty dimension pair permits a bottom test. All direct registers,
including the guard and both cursors, are below 30. The remaining blocks
are straight-line Text fragments, so their compilation emits no transfers.
-/

namespace CVPRelease.SafeStart

open LinftySVP.Algorithm (Program State Memory Instr bits addressBits run loadBits init execute
  WellFormed space)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (WordsAt PrefixIn rg)
open RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)

/-- The table starts 258 words after the exclusive end of the saved bits. -/
def a (L : ℕ) := 258 + 33 * L

/-- First free address after copying exactly N signed integers. -/
def F₀ (L N : ℕ) := a L + N

theorem beyond (L : ℕ) : 258 ≤ a L ∧ CVPBase.RAM.Relocate.limit L ≤ a L := by
  unfold CVPBase.RAM.Relocate.limit CVPBase.RAM.Relocate.base a
  omega

/-- Width and address budgets are proof parameters and never instructions. -/
def window (c : Schedule) (L N : ℕ) : Window :=
  ⟨258, F₀ L N, 8*L + ScalarBounds.bits c.q + ScalarBounds.bits c.h + 32, by decide⟩

def moveWrites (L N : ℕ) : Finset ℕ := Finset.Ico 11 16 ∪ rg (a L) N

theorem mem_moveWrites {L N i : ℕ} :
    i ∈ moveWrites L N ↔ (11 ≤ i ∧ i < 16) ∨ (a L ≤ i ∧ i < F₀ L N) := by
  simp only [moveWrites, Finset.mem_union, Finset.mem_Ico, mem_rg, F₀]

/-- Registers 12 and 14 advance. Register 13 keeps the permanent base. -/
def startOps : Ops :=
  [.const r[12] 30, .const r[13] 258, .add r[13] r[13] r[6],
   .const r[14] 258, .add r[14] r[14] r[6]]

/-- Only the indirect store can write outside the low registers. -/
def copyOps : Ops :=
  [.load r[15] r[12], .store r[14] r[15],
   .add r[12] r[12] r[8], .add r[14] r[14] r[8], .sub r[11] r[11] r[8]]

def startText : Text := block startOps
def copyText : Text := block copyOps

/-- The final instruction tests the decremented count and writes nothing. -/
def loopCode (e : ℕ) : Program :=
  fragment ctl (lowered copyText) e ++ [.jmpPos 11 e]

def moveCode (e : ℕ) : Program :=
  fragment ctl (lowered startText) e ++ loopCode (e+5)

theorem move_literal (e : ℕ) : moveCode e =
    [.const 12 30, .const 13 258, .add 13 13 6, .const 14 258, .add 14 14 6,
     .load 15 12, .store 14 15, .add 12 12 8, .add 14 14 8, .sub 11 11 8,
     .jmpPos 11 (e+5)] := rfl

theorem move_length (e : ℕ) : (moveCode e).length = 11 := rfl

def lowDirect : Instr → Bool
  | .const d _ | .jmpPos d _ => decide (d < 30)
  | .add d x y | .sub d x y => decide (d < 30 ∧ x < 30 ∧ y < 30)
  | .load d x | .store d x => decide (d < 30 ∧ x < 30)
  | _ => false

theorem low_code (e : ℕ) : (moveCode e).all lowDirect = true := rfl

/-- Dynamic addresses are checked as integers before conversion to naturals. -/
def Access (L N : ℕ) (u : Memory) (op : Instr) : Prop :=
  lowDirect op = true ∧ match op with
    | .load _ p => 30 ≤ u p ∧ u p < ↑(30 + N : ℕ)
    | .store p _ => ↑(a L) ≤ u p ∧ u p < ↑(F₀ L N)
    | .sub _ x y => u y ≤ u x
    | _ => True

/-- Only after the last store, load both dimensions from their new homes.
The exhausted count is zero. The end cursor gives the free pointer and
the exact word count. Dividing the parser's stop by 33 recovers L. -/
def publishOps (c : Schedule) : Ops :=
  [.load r[204] r[13], .add r[200] r[13] r[8], .load r[200] r[200],
   .const r[201] c.q, .const r[202] c.h, .add r[203] r[13] r[11],
   .const r[205] 33, .ediv r[205] r[6] r[205], .add r[206] r[14] r[11],
   .sub r[207] r[14] r[13]]

def publishText (c : Schedule) : Text := block (publishOps c)
def publishWrites : Finset ℕ := rg 200 8

theorem publish_size (c : Schedule) : (lowered (publishText c)).size = 10 := rfl

/-- The ordinary structured bank becomes available at the start of this text. -/
def gate (c : Schedule) (yes no : Text) : Text :=
  .seq (publishText c) (Branch.routeText yes no)

def code (e : ℕ) (c : Schedule) (yes no : Text) : Program :=
  Input.code e ++ (moveCode (e+88) ++ fragment ctl (lowered (gate c yes no)) (e+99))

/-- A literal program at zero with independently replaceable continuations. -/
def program (c : Schedule) (yes no : Text) : Program :=
  Input.loader ++ (moveCode 88 ++ fragment ctl (lowered (gate c yes no)) 99)

theorem gate_size (c : Schedule) (yes no : Text) :
    (lowered (gate c yes no)).size = 81 + (lowered yes).size + (lowered no).size := by
  change 10 + (68 + ((lowered yes).size + (lowered no).size + 3)) = _
  omega

def endPC (e : ℕ) (yes no : Text) := e + 180 + (lowered yes).size + (lowered no).size

theorem code_length (e : ℕ) (c : Schedule) (yes no : Text) :
    (code e c yes no).length = 180 + (lowered yes).size + (lowered no).size := by
  rw [code, List.length_append, List.length_append, Input.code_length, move_length,
    LinftySVP.Algorithm.Structured.fragment_length, gate_size]
  omega

/-- Entry PC before the first instruction of the selected continuation. -/
def armPC (e : ℕ) (no : Text) (on : Bool) :=
  if on then e + 180 + (lowered no).size else e + 178

end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.a
#print axioms CVPRelease.SafeStart.F₀
#print axioms CVPRelease.SafeStart.window
#print axioms CVPRelease.SafeStart.startText
#print axioms CVPRelease.SafeStart.copyText
#print axioms CVPRelease.SafeStart.loopCode
#print axioms CVPRelease.SafeStart.moveCode
#print axioms CVPRelease.SafeStart.publishText
#print axioms CVPRelease.SafeStart.gate
#print axioms CVPRelease.SafeStart.code
#print axioms CVPRelease.SafeStart.program
#print axioms CVPRelease.SafeStart.low_code
