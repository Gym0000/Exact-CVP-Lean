import ExactCVP.ReleaseAuxLedgerRequest

/-!
# Relocation of the installed emission

Use the existing structured fragment lemma for each piece of text.
The counter loop and the two arms of the child-count dispatch have
explicit jumps, whose destinations move with the code.
-/
namespace CVPRelease.AuxLedger

open LinftySVP.Algorithm (Program)
open GaussRAM (relocate fragment_shift)

/-- Relocating a fragment from an arbitrary internal offset. -/
def Relocates (f : ℕ → Program) : Prop :=
  ∀ base pc, f (base+pc) = (f pc).map (relocate base)

theorem Relocates.append {f g : ℕ → Program} (hf : Relocates f) (hg : Relocates g)
    (offset : ℕ) : Relocates (fun pc => f pc ++ g (pc+offset)) := by
  intro base pc
  simp only [List.map_append,Nat.add_assoc,hf base pc,hg base (pc+offset)]

theorem Relocates.loop {body : ForestLoop.Kernel} (h : Relocates body) :
    Relocates (ForestLoop.program body) := by
  have setup : Relocates ForestArgs.image := fun base pc => fragment_shift base _ pc
  apply setup.append _ 87
  intro base pc
  simp only [ForestLoop.code,ForestLoop.guard,ForestLoop.donePC,ForestLoop.endPC,
    List.map_append,List.map_cons,List.map_nil,relocate,Nat.add_assoc,h base (pc+2),
    List.length_map]

theorem vacant_shift : Relocates VacantForest.code :=
  Relocates.loop (body := EmptyTree.code) (fun base pc => fragment_shift base _ pc)

theorem fresh_shift : Relocates (FreshForest.program false) := by
  have head : Relocates (FreshForest.pre false) := fun base pc => fragment_shift base _ pc
  have tail : Relocates TreeAppend.image := fun base pc => fragment_shift base _ pc
  exact (head.append tail (FreshForest.offset false+35)).loop

theorem switch_shift : Relocates (ForestSwitch.program false) := by
  intro base pc
  simp only [ForestSwitch.program,ForestSwitch.body,ForestSwitch.exitPC,ForestSwitch.start,
    List.map_append,List.map_cons,List.map_nil,relocate,Nat.add_assoc,
    vacant_shift base (pc+1),fresh_shift base (pc+1283),FreshForest.program_length,
    List.length_map]

theorem publish_shift : Relocates AuxPublish.program := by
  intro base pc
  simp only [AuxPublish.program,Transfers.program,ScheduleRAM.code,AuxFinish.initProgram,
    List.map_append,Nat.add_assoc,fragment_shift base]

theorem prelude_shift : Relocates AuxSeal.prelude := by
  have entry : Relocates AuxEntry.program := fun base pc => fragment_shift base _ pc
  have chart : Relocates AuxChart.program := by
    intro base pc
    simp only [AuxChart.program,Transfers.program,ScheduleRAM.code,AuxRows.image,
      List.map_append,Nat.add_assoc,fragment_shift base]
  intro base pc
  simp only [AuxSeal.prelude,List.map_append,Nat.add_assoc,entry base pc,
    chart base (pc+1082),publish_shift base (pc+1305)]

/-- Static identity required by the single-copy rise loop. -/
theorem positioned : AuxRequest.Positioned := by
  have finish : Relocates AuxFinish.program := fun base pc => fragment_shift base _ pc
  have walk : Relocates AuxWalk.program := switch_shift.append finish 3175
  exact fun pc => prelude_shift.append walk 1353 pc 0

#print axioms AuxEntry.program
#print axioms AuxChart.program
#print axioms AuxPublish.program
#print axioms ForestSwitch.program
#print axioms AuxFinish.program
#print axioms AuxSeal.program
#print axioms AuxRequest.body
#print axioms ListSpine.program
#print axioms positioned

end CVPRelease.AuxLedger
