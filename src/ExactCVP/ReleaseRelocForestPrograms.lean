import ExactCVP.ReleaseRelocForestLoop

/-!
# Relocation of the resolved forest callers

Each large compiled subroutine is handled by the theorem for its source
text. The hand-written jumps are handled by their actual target labels.
-/

namespace CVPRelease.RelocForest

open LinftySVP.Algorithm (Program)
open ForestLoop (Kernel)
open Guest (Placed)
open GaussRAM (relocate)

theorem empty_tree : Relocatable EmptyTree.code := text_relocatable EmptyTree.program

theorem vacant : Relocatable VacantForest.code := loop_program empty_tree

theorem tree_head : Relocatable TreeHead.image := text_relocatable TreeHead.text

theorem tree_cached : Relocatable TreeHead.Cached.image := text_relocatable TreeHead.Cached.text

theorem tree_append : Relocatable TreeAppend.image := text_relocatable TreeAppend.program

theorem fresh_pre (mode : Bool) : Relocatable (FreshForest.pre mode) := by
  cases mode
  · exact tree_head
  · exact tree_cached

theorem fresh_code (mode : Bool) : Relocatable (FreshForest.code mode) :=
  (fresh_pre mode).after tree_append (FreshForest.offset mode + 35)

theorem fresh (mode : Bool) : Relocatable (FreshForest.program mode) :=
  loop_program (fresh_code mode)

theorem switch_start : Label ForestSwitch.start := Label.fixed 1283

theorem switch_exit (mode : Bool) : Label (ForestSwitch.exitPC mode) :=
  switch_start.next (fresh mode)

/-- The skip over the full branch addresses its *end*, so its destination
depends on the chosen mode even when there are no children. -/
theorem switch_body (mode : Bool) : Relocatable (ForestSwitch.body mode) :=
  (vacant.offset 1).append (((switch_exit mode).jump 113).append
    ((fresh mode).at_label switch_start))

theorem forest_switch (mode : Bool) : Relocatable (ForestSwitch.program mode) :=
  (switch_start.jump 150).append (switch_body mode)

theorem aux_rows : Relocatable AuxRows.image := text_relocatable AuxRows.text

theorem aux_chart : Relocatable AuxChart.program :=
  (transfers AuxChart.zero).after aux_rows 2

theorem aux_init : Relocatable AuxFinish.initProgram := text_relocatable AuxFinish.initText

theorem aux_publish : Relocatable AuxPublish.program :=
  (transfers AuxPublish.headers).append (((transfers AuxPublish.index).offset 10).append
    ((aux_init.offset 12).append ((transfers AuxPublish.restore).offset 46)))

theorem aux_finish : Relocatable AuxFinish.program := text_relocatable AuxFinish.caller

theorem aux_walk : Relocatable AuxWalk.program :=
  (forest_switch false).after aux_finish 3175

theorem aux_loop {cm : Kernel} (hc : Relocatable cm) :
    Relocatable (AuxFinish.loopProgram cm) :=
  (loop_code hc).append (aux_finish.at_label (loop_done hc))

theorem aux_full {cm : Kernel} (hc : Relocatable cm) :
    Relocatable (AuxFinish.fullProgram cm) :=
  (text_relocatable AuxFinish.bootText).after (aux_loop hc) 121

theorem layer_scale : Relocatable LayerScale.pre :=
  (text_relocatable LayerScale.text).after (transfers LayerScale.load) 47

theorem layer_weight : Relocatable LayerWeight.program :=
  layer_scale.after (text_relocatable WeightFrame.text) 57

theorem layer_suffix : Relocatable LayerTables.suffix :=
  (transfers LayerTables.wire).after (text_relocatable ChartPack.text) 4

theorem layer_tables : Relocatable LayerTables.program := layer_weight.after layer_suffix 523

theorem layer_prefix : Relocatable LayerTables.prefixCode :=
  layer_tables.after (transfers LayerTables.bump) 758

theorem layer_original : Relocatable LayerTables.original :=
  layer_prefix.after (forest_switch true) 760

variable {P : Program} {pc base : ℕ} {mode : Bool}

/-- A state-free variant of the switch's site decomposition. -/
theorem switch_sites (site : Placed P pc (ForestSwitch.program mode pc)) :
    ForestSwitch.Sites P mode pc := by
  unfold ForestSwitch.program ForestSwitch.body at site
  have entry := Compile.placed_left site
  have rest := Compile.placed_right site
  rw [List.length_singleton] at rest
  have full := Compile.placed_right rest
  rw [VacantForest.length] at full
  exact ⟨entry 0 (by simp), Compile.placed_left rest,
    Compile.placed_left full 0 (by simp), Compile.placed_right full⟩

theorem exit_eq (mode : Bool) (pc : ℕ) :
    ForestSwitch.exitPC mode pc = pc + (if mode then 3318 else 3175) := by
  rw [ForestSwitch.end_eq, ForestSwitch.length]

/-- The vacant backedge precedes the skip. The fresh backedge is the last
instruction of the switch, just before its mode-dependent return address. -/
theorem switch_boundaries (mode : Bool) (pc : ℕ) :
    ForestLoop.endPC EmptyTree.code (pc + 88) = pc + 1281 ∧
    ForestLoop.donePC EmptyTree.code (pc + 88) = pc + 1282 ∧
    ForestLoop.endPC (FreshForest.code mode) (pc + 1370) =
      pc + (if mode then 3317 else 3174) ∧
    ForestLoop.donePC (FreshForest.code mode) (pc + 1370) = ForestSwitch.exitPC mode pc := by
  simp only [ForestLoop.donePC, ForestLoop.endPC, EmptyTree.length,
    FreshForest.length, FreshForest.offset, exit_eq]
  cases mode <;> simp [Nat.add_assoc]

/-- Absolute fetches, including both nested loops, even if the first
branch at runtime makes one of them unreachable. -/
structure SwitchFetch (P : Program) (mode : Bool) (pc : ℕ) : Prop where
  dispatch : P[pc]? = some (.jmpPos 150 (pc + 1283))
  vacantInit : Placed P (pc + 1) (ForestArgs.image (pc + 1))
  vacantTest : P[pc + 88]? = some (.jmpPos 119 (pc + 90))
  vacantExit : P[pc + 89]? = some (.jmpPos 113 (pc + 1282))
  vacantTree : Placed P (pc + 90) (EmptyTree.code (pc + 90))
  vacantBack : P[pc + 1281]? = some (.jmpPos 113 (pc + 88))
  skip : P[pc + 1282]? = some (.jmpPos 113 (pc + (if mode then 3318 else 3175)))
  freshInit : Placed P (pc + 1283) (ForestArgs.image (pc + 1283))
  freshTest : P[pc + 1370]? = some (.jmpPos 119 (pc + 1372))
  freshExit : P[pc + 1371]? = some (.jmpPos 113 (pc + (if mode then 3318 else 3175)))
  freshTree : Placed P (pc + 1372) (FreshForest.code mode (pc + 1372))
  freshBack : P[pc + (if mode then 3317 else 3174)]? = some (.jmpPos 113 (pc + 1370))

theorem switch_fetch (site : Placed P pc (ForestSwitch.program mode pc)) :
    SwitchFetch P mode pc := by
  have loc := switch_sites site
  obtain ⟨init₀, v⟩ := loop_sites (cm := EmptyTree.code) loc.zero
  obtain ⟨init₁, f⟩ := loop_sites (cm := FreshForest.code mode) loc.full
  obtain ⟨vback, vexit, fback, fexit⟩ := switch_boundaries mode pc
  refine ⟨loc.test, init₀, v.test, ?_, v.visit, ?_, ?_, init₁, f.test, ?_, f.visit, ?_⟩
  · rw [← vexit]
    exact v.leave
  · rw [← vback]
    exact v.again
  · rw [← exit_eq]
    exact loc.skip
  · rw [← exit_eq, ← fexit]
    exact f.leave
  · rw [← fback]
    exact f.again

theorem switch_installed
    (site : Placed P (base + pc) ((ForestSwitch.program mode pc).map (relocate base))) :
    SwitchFetch P mode (base + pc) :=
  switch_fetch ((forest_switch mode).placed site)

/-- In the original-rank caller the skip and the fresh exit both land
exactly at the end of the installed image. -/
theorem original_sites (site : Placed P base ((LayerTables.original 0).map (relocate base))) :
    Placed P base (LayerTables.prefixCode base) ∧
    Placed P (base + 760) (ForestSwitch.program true (base + 760)) ∧
    SwitchFetch P true (base + 760) ∧
    ForestSwitch.exitPC true (base + 760) = base + 4078 ∧
    base + (LayerTables.original base).length = base + 4078 := by
  have all := layer_original.installed site
  unfold LayerTables.original at all
  have sw := Compile.placed_right all
  rw [LayerTables.prefix_length] at sw
  exact ⟨Compile.placed_left all, sw, switch_fetch sw, (exit_eq ..).trans rfl,
    congrArg (base + ·) (LayerTables.original_length _)⟩

/-- The auxiliary switch hands its two arms to the very same selector. -/
theorem walk_sites (site : Placed P pc (AuxWalk.program pc)) :
    Placed P pc (ForestSwitch.program false pc) ∧
    SwitchFetch P false pc ∧
    ForestSwitch.exitPC false pc = pc + 3175 ∧
    Placed P (pc + 3175) (AuxFinish.program (pc + 3175)) ∧
    pc + (AuxWalk.program pc).length = pc + 3660 := by
  unfold AuxWalk.program at site
  have sw := Compile.placed_left site
  have tail := Compile.placed_right site
  rw [show (ForestSwitch.program false pc).length = 3175 from ForestSwitch.length ..] at tail
  exact ⟨sw, switch_fetch sw, exit_eq .., tail, congrArg (pc + ·) (AuxWalk.length _)⟩

#print axioms EmptyTree.code
#print axioms VacantForest.code
#print axioms FreshForest.code
#print axioms FreshForest.program
#print axioms AuxFinish.fullProgram
#print axioms AuxFinish.program
#print axioms AuxFinish.initProgram
#print axioms TreeHead.image
#print axioms TreeHead.Cached.image
#print axioms TreeAppend.image
#print axioms Transfers.program
#print axioms AuxRows.image
#print axioms LayerTables.program
#print axioms empty_tree
#print axioms vacant
#print axioms tree_head
#print axioms tree_cached
#print axioms tree_append
#print axioms fresh_pre
#print axioms fresh_code
#print axioms fresh
#print axioms switch_start
#print axioms switch_exit
#print axioms switch_body
#print axioms forest_switch
#print axioms aux_rows
#print axioms aux_chart
#print axioms aux_init
#print axioms aux_publish
#print axioms aux_finish
#print axioms aux_walk
#print axioms aux_loop
#print axioms aux_full
#print axioms layer_scale
#print axioms layer_weight
#print axioms layer_suffix
#print axioms layer_tables
#print axioms layer_prefix
#print axioms layer_original
#print axioms switch_sites
#print axioms exit_eq
#print axioms switch_boundaries
#print axioms SwitchFetch
#print axioms switch_fetch
#print axioms switch_installed
#print axioms original_sites
#print axioms walk_sites

end CVPRelease.RelocForest
