import ExactCVP.ReleaseBucketJoint
import ExactCVP.ReleaseGroupBuild
import ExactCVP.ReleaseBudgetGate
import ExactCVP.ReleaseDenseCoeffProgram

/-! # The first dense guard and the physical call to group construction

The quota is already in 102. Save the three worker outputs before the
builder borrows them. Compute both signed differences, using the full
count even when no ID words were emitted. A failed guard executes a one
word assignment and the compiler's two-instruction jump over the call.
-/

namespace CVPRelease.GroupGate

open LinftySVP.Algorithm (Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- Registers 252, 253, 254 save K, base, and the emission bit respectively.
The comparison uses the signed excess in 27. Save the balance in 251. -/
def measureOps : Ops :=
  [.const r[26] 0, .add r[252] r[214] r[26], .add r[253] r[213] r[26],
   .add r[254] r[215] r[26], .add r[26] r[122] r[123], .add r[26] r[26] r[214],
   .sub r[27] r[26] r[102], .sub r[251] r[102] r[26]]

def guardText : Text := .seq (block measureOps) (BudgetGate.nonposBit r[250])

/-- Set the rejection word to zero, install all thirteen ports and set
248 to base + K + K. This block executes only on the positive arm. -/
def setupOps : Ops :=
  [.const r[255] 0, .add r[210] r[120] r[255], .add r[211] r[121] r[255],
   .add r[212] r[126] r[255], .add r[217] r[130] r[255], .add r[218] r[128] r[255],
   .add r[220] r[123] r[255], .add r[221] r[252] r[255], .add r[222] r[129] r[255],
   .add r[223] r[131] r[255], .add r[224] r[253] r[255], .add r[228] r[127] r[255],
   .add r[247] r[122] r[255], .add r[248] r[253] r[252], .add r[248] r[248] r[252]]

def acceptedText : Text := .seq (block setupOps) GroupBuild.buildText
def branch : Text := .ifPos r[250] acceptedText (.atom (.const r[255] 1))
def code : Text := .seq guardText branch
def program (pc : ℕ) : Program := fragment ctl (lowered code) pc

def jointText : Text := .seq BucketJoint.code code
def jointProgram (pc : ℕ) : Program := fragment ctl (lowered jointText) pc

theorem clean : coinFree (lowered code) = true := rfl
theorem guard_size : (lowered guardText).size = 13 := rfl
theorem setup_size : (lowered (block setupOps)).size = 15 := rfl
theorem code_size : (lowered code).size = 447 := rfl
theorem joint_size : (lowered jointText).size = 770 := rfl

theorem program_length (pc : ℕ) : (program pc).length = 447 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, code_size]

theorem joint_length (pc : ℕ) : (jointProgram pc).length = 770 := by
  rw [jointProgram, LinftySVP.Algorithm.Structured.fragment_length, joint_size]

/-- Explicit relocation, including the real transfer at offset 16. -/
theorem program_eq (pc : ℕ) :
    program pc = fragment ctl (lowered guardText) pc ++
      ([.jmpPos 250 (pc+17), .const 255 1, .const 256 1, .jmpPos 256 (pc+447)] ++
        (fragment ctl (lowered (block setupOps)) (pc+17) ++ GroupBuild.program (pc+32))) := by
  change fragment ctl (.seq (lowered guardText) (.ifPos 250
    (.seq (lowered (block setupOps)) (lowered GroupBuild.buildText))
    (lowered (.atom (.const r[255] 1))))) pc = _
  rw [LinftySVP.Algorithm.Structured.fragment_seq, guard_size,
    LinftySVP.Algorithm.Structured.fragment_ifPos, LinftySVP.Algorithm.Structured.fragment_seq,
    setup_size]
  rfl

theorem joint_eq (pc : ℕ) :
    jointProgram pc = BucketJoint.program pc ++ program (pc+323) := by
  change fragment ctl (.seq (lowered BucketJoint.code) (lowered code)) pc = _
  rw [LinftySVP.Algorithm.Structured.fragment_seq, BucketJoint.code_size]
  rfl

variable {P : Program} {pc : ℕ}

theorem split (h : At P pc (jointProgram pc)) :
    At P pc (BucketJoint.program pc) ∧ At P (pc+323) (program (pc+323)) := by
  change At P pc (fragment ctl (.seq (lowered BucketJoint.code) (lowered code)) pc) at h
  exact ⟨h.first,h.second⟩

theorem placement (h : At P pc (program pc)) :
    At P (pc+13) [.jmpPos 250 (pc+17), .const 255 1, .const 256 1, .jmpPos 256 (pc+447)] ∧
    At P (pc+32) (GroupBuild.program (pc+32)) := by
  rw [program_eq] at h
  have rest := h.right
  rw [LinftySVP.Algorithm.Structured.fragment_length, guard_size] at rest
  have call := rest.right.right
  rw [LinftySVP.Algorithm.Structured.fragment_length, setup_size] at call
  exact ⟨rest.left,call⟩

#print axioms measureOps
#print axioms guardText
#print axioms setupOps
#print axioms acceptedText
#print axioms branch
#print axioms code
#print axioms program
#print axioms jointText
#print axioms jointProgram
#print axioms clean
#print axioms guard_size
#print axioms setup_size
#print axioms code_size
#print axioms joint_size
#print axioms program_length
#print axioms joint_length
#print axioms joint_eq
#print axioms split
#print axioms program_eq
#print axioms placement

end CVPRelease.GroupGate
