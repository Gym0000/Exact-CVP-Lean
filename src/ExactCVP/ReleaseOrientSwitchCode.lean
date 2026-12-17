import ExactCVP.ReleaseOrientFork
import ExactCVP.ReleaseGroupEngine
import ExactCVP.ReleaseFlagStage

/-!
# A returning orientation image with a relocated program slot

Only the slot and absolute entry address determine the instructions. The
slot can contain arbitrary instructions, including jumps to linked code.
Its length is used only at the address where it is actually installed.
-/

namespace CVPRelease.OrientSwitch

open LinftySVP.Algorithm (Program)
open LinftySVP.Algorithm.Structured (At fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open OrientFork (front finish sparse front_size finish_size sparse_size)

/-- A linker can specialize the image and its length to the actual entry PC. -/
abbrev Slot := ℕ → Program

def densePC (pc : ℕ) := pc + 29
def foldPC (body : Slot) (pc : ℕ) := densePC pc + (body (densePC pc)).length
def sparsePC (body : Slot) (pc : ℕ) := foldPC body pc + 128
def exitPC (body : Slot) (pc : ℕ) := sparsePC body pc + 146

/-- The dense return falls through to the score fold. Only that arm
executes the two instructions which transfer over the sparse search. -/
def program (body : Slot) (pc : ℕ) : Program :=
  fragment ctl (lowered front) pc ++
    ([.jmpPos 210 (sparsePC body pc)] ++
    (body (densePC pc) ++
    (fragment ctl (lowered finish) (foldPC body pc) ++
    ([.const ctl 1, .jmpPos ctl (exitPC body pc)] ++
      fragment ctl (lowered sparse) (sparsePC body pc)))))

theorem length (body : Slot) (pc : ℕ) :
    (program body pc).length = (body (pc+29)).length + 303 := by
  simp only [program, List.length_append, List.length_cons, List.length_nil,
    fragment_length, front_size, finish_size, sparse_size, densePC]
  omega

theorem exit_eq (body : Slot) (pc : ℕ) : exitPC body pc = pc + (program body pc).length := by
  rw [length]
  unfold exitPC sparsePC foldPC densePC
  omega

theorem sites (body : Slot) (pc : ℕ) :
    pc+28 < densePC pc ∧ densePC pc ≤ foldPC body pc ∧
    foldPC body pc + 126 + 2 = sparsePC body pc ∧ densePC pc < sparsePC body pc ∧
    sparsePC body pc + 146 = exitPC body pc := by
  unfold exitPC sparsePC foldPC densePC
  omega

variable {body : Slot} {P : Program} {pc : ℕ}

/-- Placement of every fixed fragment, the dispatch and the unmodified
slot in an arbitrary enclosing program. -/
structure Placed (P : Program) (pc : ℕ) (body : Slot) : Prop where
  start : At P pc (fragment ctl (lowered front) pc)
  jump : P[pc+28]? = some (.jmpPos 210 (sparsePC body pc))
  dense : Guest.Placed P (densePC pc) (body (densePC pc))
  fold : At P (foldPC body pc) (fragment ctl (lowered finish) (foldPC body pc))
  back : At P (foldPC body pc+126) [.const ctl 1, .jmpPos ctl (exitPC body pc)]
  search : At P (sparsePC body pc) (fragment ctl (lowered sparse) (sparsePC body pc))

theorem placement (put : At P pc (program body pc)) : Placed P pc body := by
  unfold program at put
  have tail := put.right
  rw [fragment_length, front_size] at tail
  have arm := tail.right
  have rest := arm.right
  have last := rest.right
  rw [fragment_length, finish_size] at last
  exact ⟨put.left, tail.left 0 (by simp), arm.left, rest.left, last.left, last.right⟩

theorem embedded (put : Guest.Placed P pc (program body pc)) :
    At P (pc+6) (OrientTest.codeAt (pc+6)) ∧
    At P (densePC pc) (body (densePC pc)) ∧
    At P (foldPC body pc+7) (ScoreFold.pairProgram (foldPC body pc+7)) ∧
    At P (sparsePC body pc+17) (SparsePairs.searchProgram (sparsePC body pc+17)) := by
  have h := placement put
  exact ⟨h.start.second, h.dense, h.fold.second.second, h.search.second⟩

#print axioms densePC
#print axioms foldPC
#print axioms sparsePC
#print axioms exitPC
#print axioms program
#print axioms length
#print axioms exit_eq
#print axioms sites
#print axioms placement
#print axioms embedded

end CVPRelease.OrientSwitch
