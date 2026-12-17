import ExactCVP.ReleaseQueryRAM
import ExactCVP.ReleaseNetCall
import ExactCVP.ReleaseMoveDraw
import ExactCVP.ReleaseSvcRate

/-! # The single-call host image and its physical addresses -/

namespace CVPRelease.Issued

open LinftySVP.Algorithm (Program)
open LinftySVP.Algorithm.Structured (At fragment fragment_length)
open LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered (block)

/-- One length header followed by exactly the tags written by the stream encoder. -/
def out (p l : ℕ) := p + 1 + l

/-- The copied guest output has its own header. -/
def dst (p l : ℕ) := out p l + 1 + ShortBits.cap l

/-- The journal and guest data begin immediately after the integer array. -/
def frontier (p l : ℕ) := dst p l + ShortBits.cap l

/-- Load the actual header before writing any register. Save both arguments
needed after the service and copy the rank and wire pointer. -/
def saveOps : Ops :=
  [.load ⟨14, by decide⟩ ⟨204, by decide⟩,
   .mul ⟨15, by decide⟩ ⟨14, by decide⟩ ⟨14, by decide⟩,
   .const ⟨217, by decide⟩ 1,
   .mul ⟨16, by decide⟩ ⟨222, by decide⟩ ⟨217, by decide⟩,
   .mul ⟨17, by decide⟩ ⟨226, by decide⟩ ⟨217, by decide⟩,
   .mul ⟨12, by decide⟩ ⟨231, by decide⟩ ⟨217, by decide⟩,
   .mul ⟨228, by decide⟩ ⟨204, by decide⟩ ⟨217, by decide⟩]

def addressOps : Ops :=
  [.add ⟨216, by decide⟩ ⟨228, by decide⟩ ⟨217, by decide⟩,
   .add ⟨216, by decide⟩ ⟨216, by decide⟩ ⟨14, by decide⟩,
   .add ⟨13, by decide⟩ ⟨216, by decide⟩ ⟨217, by decide⟩,
   .add ⟨13, by decide⟩ ⟨13, by decide⟩ ⟨15, by decide⟩,
   .add ⟨220, by decide⟩ ⟨13, by decide⟩ ⟨15, by decide⟩]

def prologue : Text := .seq (block saveOps) (block addressOps)
def setup (pc : ℕ) : Program := fragment ctl (lowered prologue) pc

def program (pc : ℕ) (S : Program) : Program :=
  QueryRAM.wireCode pc ++ (setup (pc+125) ++ Decode.code (pc+137) S)

theorem setup_eq (pc : ℕ) : setup pc =
    [.load 14 204, .mul 15 14 14, .const 217 1, .mul 16 222 217, .mul 17 226 217,
     .mul 12 231 217, .mul 228 204 217, .add 216 228 217, .add 216 216 14,
     .add 13 216 217, .add 13 13 15, .add 220 13 15] := rfl

theorem deterministic : RSA.Machine.Primitives.coinFree (lowered prologue) = true := rfl
theorem size : (lowered prologue).size = 12 := rfl

theorem wire_length (pc : ℕ) : (QueryRAM.wireCode pc).length = 125 := by
  rw [QueryRAM.wireCode, fragment_length, QueryRAM.wire_size]

theorem setup_length (pc : ℕ) : (setup pc).length = 12 := by
  rw [setup, fragment_length, size]

theorem program_length (pc : ℕ) (S : Program) :
    (program pc S).length = 252 + 16 * S.length := by
  rw [program, List.length_append, List.length_append, wire_length, setup_length, Decode.code_length]
  omega

theorem parts {H S : Program} {pc : ℕ} (pl : At H pc (program pc S)) :
    At H pc (QueryRAM.wireCode pc) ∧ At H (pc+125) (setup (pc+125)) ∧
    Guest.Placed H (pc+137) (Decode.code (pc+137) S) := by
  unfold program at pl
  have rest := pl.right
  rw [wire_length] at rest
  have last := rest.right
  rw [setup_length] at last
  exact ⟨pl.left, rest.left, last⟩

theorem embedded (before S after : Program) :
    At (before ++ program before.length S ++ after) before.length (program before.length S) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

#print axioms prologue
#print axioms setup
#print axioms program
#print axioms parts
#print axioms embedded

end CVPRelease.Issued
