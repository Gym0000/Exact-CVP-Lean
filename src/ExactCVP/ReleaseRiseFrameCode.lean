import ExactCVP.ReleaseSpill
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseForestRun
import ExactCVP.ReleaseLayerOriginal
import ExactCVP.ReleaseSpineRise
import ExactCVP.ReleaseTabAllocate
import ExactCVP.ReleaseFlagStage

/-! # The two fixed fragments around a positioned projection worker -/

namespace CVPRelease.RiseFrame

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_seq fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg)
open Spec (Coeff)
open FlagImage (Local Stage)

/-- Only fields live across emission. In particular there is no saved child,
projected descriptor, old frontier or previous value of the link. -/
def fields : List Reg :=
  [⟨160,by decide⟩, ⟨161,by decide⟩, ⟨162,by decide⟩, ⟨163,by decide⟩, ⟨165,by decide⟩,
   ⟨166,by decide⟩, ⟨205,by decide⟩, ⟨217,by decide⟩, ⟨218,by decide⟩]
def free : Reg := ⟨164,by decide⟩
def link : Reg := ⟨159,by decide⟩

/-- Set the link before advancing the frontier. -/
def publish : Ops :=
  [.const ⟨20,by decide⟩ 0, .add link free ⟨20,by decide⟩, .const ⟨20,by decide⟩ 9, .add free link ⟨20,by decide⟩]

def outputs : List Transfers.Link :=
  [(free,⟨113,by decide⟩), (⟨167,by decide⟩,⟨218,by decide⟩), (⟨168,by decide⟩,⟨41,by decide⟩)]
def capture : Ops := Transfers.ops outputs

def enter : Text := .seq (Spill.saveText fields free) (block publish)
def leave : Text := .seq (block capture) (Spill.restoreText fields link)
def wrap (worker : Text) : Text := .seq enter (.seq worker leave)

def enterCode : Program := Spill.saveCode fields free ++ ScheduleRAM.code (block publish) 0
def leaveCode : Program := Transfers.program outputs 0 ++ Spill.restoreCode fields link

abbrev Slot := ℕ → Program

/-- The worker sees its own absolute PC. Its length can depend on that PC. -/
def program (slot : Slot) (pc : ℕ) : Program :=
  enterCode ++ (slot (pc+31) ++ leaveCode)

def resumePC (slot : Slot) (pc : ℕ) := pc+31+(slot (pc+31)).length

theorem fields_length : fields.length = 9 := rfl
theorem save_valid : Spill.Valid free fields := by
  refine ⟨by decide, ?_⟩
  simp [fields,free]
theorem restore_valid : Spill.Valid link fields := by
  refine ⟨by decide, ?_⟩
  simp [fields,link]
theorem outputs_valid : Transfers.valid outputs := by
  refine ⟨by decide,by decide,?_⟩
  simp [outputs,Transfers.src,Transfers.dest,free]

theorem enter_length : enterCode.length = 31 := by
  rw [enterCode,List.length_append,Spill.saveCode,Spill.image_length,ScheduleRAM.block_length]
  rfl

theorem leave_length : leaveCode.length = 31 := by
  rw [leaveCode,List.length_append,Transfers.length,Spill.restoreCode,Spill.image_length]
  rfl

theorem program_length (slot : Slot) (pc : ℕ) :
    (program slot pc).length = 62 + (slot (pc+31)).length := by
  rw [program,List.length_append,List.length_append,enter_length,leave_length]
  omega

theorem exit_pc (slot : Slot) (pc : ℕ) :
    resumePC slot pc + 31 = pc + (program slot pc).length := by
  rw [program_length,resumePC]
  omega

theorem enter_image (pc : ℕ) : fragment ctl (lowered enter) pc = enterCode := by
  change fragment ctl (.seq (lowered (Spill.saveText fields free)) (lowered (block publish))) pc = _
  rw [fragment_seq,enterCode]
  exact congrArg₂ List.append (Spill.fixed .save free fields _)
    (WalkAdvance.block_fixed publish _ 0)

theorem leave_image (pc : ℕ) : fragment ctl (lowered leave) pc = leaveCode := by
  change fragment ctl (.seq (lowered (block capture)) (lowered (Spill.restoreText fields link))) pc = _
  rw [fragment_seq,leaveCode]
  exact congrArg₂ List.append (WalkAdvance.block_fixed capture _ 0)
    (Spill.fixed .restore link fields _)

theorem enter_size : (lowered enter).size = 31 := by
  rw [← fragment_length ctl _ 0,enter_image,enter_length]

theorem leave_size : (lowered leave).size = 31 := by
  rw [← fragment_length ctl _ 0,leave_image,leave_length]

theorem wrap_image (worker : Text) (pc : ℕ) :
    fragment ctl (lowered (wrap worker)) pc = program (ScheduleRAM.code worker) pc := by
  change fragment ctl (.seq (lowered enter) (.seq (lowered worker) (lowered leave))) pc = _
  rw [fragment_seq,fragment_seq,enter_image,leave_image,enter_size]
  rfl

theorem sites {H : Program} {slot : Slot} {pc : ℕ}
    (site : Guest.Placed H pc (program slot pc)) :
    Guest.Placed H pc enterCode ∧ Guest.Placed H (pc+31) (slot (pc+31)) ∧
    Guest.Placed H (resumePC slot pc) leaveCode := by
  unfold program at site
  have tail := Compile.placed_right site
  rw [enter_length] at tail
  exact ⟨Compile.placed_left site, Compile.placed_left tail, Compile.placed_right tail⟩

open GaussRAM (relocate)

/-- The only relocation obligation concerns the code inserted in the slot. -/
theorem program_relocate (slot : Slot)
    (shift : ∀ p, slot p = (slot 0).map (relocate p)) (pc : ℕ) :
    program slot pc = (program slot 0).map (relocate pc) := by
  have left : enterCode.map (relocate pc) = enterCode := by
    rw [← enter_image 0, ← GaussRAM.fragment_shift, enter_image, enter_image]
  have right : leaveCode.map (relocate pc) = leaveCode := by
    rw [← leave_image 0, ← GaussRAM.fragment_shift, leave_image, leave_image]
  have mid : slot (pc+31) = (slot (0+31)).map (relocate pc) := by
    rw [shift (pc+31),shift (0+31),List.map_map]
    congr 1
    funext op
    cases op <;> simp [relocate, Nat.add_assoc]
  rw [program,program,List.map_append,List.map_append,left,right,mid]

#print axioms fields
#print axioms publish
#print axioms capture
#print axioms wrap
#print axioms enterCode
#print axioms leaveCode
#print axioms program
#print axioms program_length
#print axioms wrap_image
#print axioms sites
#print axioms program_relocate

end CVPRelease.RiseFrame
