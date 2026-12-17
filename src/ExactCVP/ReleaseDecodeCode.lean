import ExactCVP.ReleaseTags
import ExactCVP.ReleaseParse

/-!
# Return code for a vector call

The setup reads only the gate's control words and the caller's saved
destination. Its multiplication also handles a signed length of minus one.
The parser and the rank test use their existing register conventions.
-/

namespace CVPRelease.Decode

open Guest
open LinftySVP.Algorithm (Program Memory State bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib.Compose

/-- A failed gate gives an empty scan even when the copied header was nonzero. -/
def setupOps : Ops :=
  [.mul ⟨0, by decide⟩ ⟨225, by decide⟩ ⟨227, by decide⟩,
   .const ⟨2, by decide⟩ 0,
   .add ⟨1, by decide⟩ ⟨226, by decide⟩ ⟨2, by decide⟩,
   .add ⟨7, by decide⟩ ⟨13, by decide⟩ ⟨2, by decide⟩]

def setup : Text := block setupOps

def text : Text := .seq setup (.seq Parse.Dynamic.text Parse.rankText)

/-- The physical image following the tag gate. -/
def image (pc : ℕ) : Program := fragment ctl (lowered text) pc

def entry (pc size : ℕ) := pc + (70 + 16 * size)

def code (pc : ℕ) (G : Program) : Program :=
  Tags.callCode pc G ++ image (entry pc G.length)

theorem setup_code (pc : ℕ) : fragment ctl (lowered setup) pc =
    [.mul 0 225 227, .const 2 0, .add 1 226 2, .add 7 13 2] := rfl

theorem image_eq (pc : ℕ) : image pc =
    fragment ctl (lowered setup) pc ++ (Parse.Dynamic.image (pc+4) ++
      fragment ctl (lowered Parse.rankText) (pc+40)) := rfl

theorem clean : RSA.Machine.Primitives.coinFree (lowered text) = true := rfl

@[simp] theorem image_length (pc : ℕ) : (image pc).length = 45 := by
  rw [image, LinftySVP.Algorithm.Structured.fragment_length]
  rfl

@[simp] theorem code_length (pc : ℕ) (G : Program) :
    (code pc G).length = 115 + 16 * G.length := by
  rw [code, List.length_append, Tags.call_length, image_length]
  omega

theorem placed_code (pre G post : Program) :
    Placed (pre ++ code pre.length G ++ post) pre.length (code pre.length G) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

variable {H G : Program} {m : Memory} {F pc d a c : ℕ}

theorem parts (pl : Placed H pc (code pc G)) :
    Placed H pc (Tags.callCode pc G) ∧ At H (entry pc G.length) (image (entry pc G.length)) := by
  unfold code at pl
  have rest := Address.placed_right pl
  rw [Tags.call_length] at rest
  exact ⟨Address.placed_left pl, rest⟩

theorem image_parts (pl : At H pc (image pc)) :
    At H pc (fragment ctl (lowered setup) pc) ∧
    At H (pc+4) (Parse.Dynamic.image (pc+4)) ∧
    At H (pc+40) (fragment ctl (lowered Parse.rankText) (pc+40)) := by
  rw [image_eq] at pl
  have rest := pl.right
  rw [setup_code, show ([.mul 0 225 227, .const 2 0, .add 1 226 2, .add 7 13 2] :
    Program).length = 4 from rfl] at rest
  have last := rest.right
  rw [Parse.Dynamic.image_length] at last
  exact ⟨pl.left, rest.left, last⟩

/-- All sizes here concern actual operands. Even the old length register
of the parser may contain an arbitrarily large signed word. -/
theorem setup_block (lo : 257 ≤ F) (ha : a ≤ F) (hd : d ≤ F) (hc : c ≤ F)
    (bit : Tags.IsBit (m 225)) (ptr : m 226 = ↑a) (len : m 227 = (c : ℤ) - 1)
    (dst : m 13 = ↑d) :
    Parse.Block (Parse.window F 0) setupOps m {0, 1, 2, 7} := by
  let w := Parse.window F 0
  have room : 257 ≤ w.hi := lo
  have A := address_word (w := w) ha
  have D := address_word (w := w) hd
  have one : bits 1 ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have B := bit.width.trans one
  have C : bits ((c : ℤ) - 1) ≤ (w.env 0).width := by
    cases c with
    | zero => exact one
    | succ c =>
      rw [Nat.cast_succ, add_sub_cancel_right]
      exact address_word (w := w) (i := c) (show c ≤ F by omega)
  have Z : bits 0 = 0 := rfl
  apply Parse.block_proof
  · change safeBlock w setupOps m
    simp [setupOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, ptr, len, dst]
    (repeat' apply And.intro) <;> first | assumption | omega
  · simp [setupOps, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.writeAddress]

theorem setup_values (m : Memory) :
    let v := evalBlock setupOps m
    v 0 = m 225 * m 227 ∧ v 1 = m 226 ∧ v 7 = m 13 := by
  simp [setupOps, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower,
    LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply]

#print axioms setupOps
#print axioms setup
#print axioms text
#print axioms image
#print axioms code
#print axioms setup_block
#print axioms image_parts

end CVPRelease.Decode
