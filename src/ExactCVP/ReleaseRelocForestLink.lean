import ExactCVP.ReleaseRelocForestHandoff

/-!
# Reuse under enclosing placements

These are link equations and fetches for the existing guard and spill
constructions. The caller supplies its own entry code and loop invariant.
-/

namespace CVPRelease.RelocForest

open LinftySVP.Algorithm (Program)
open ForestLoop (Kernel)
open GaussRAM (relocate)
open Guest (Placed)

variable {P image earlier : Program} {base pc : ℕ} {entry cm : Kernel}

/-- Parenthesization does not affect either the words or their addresses. -/
theorem chain_assoc (a b c : Kernel) : chain (chain a b) c = chain a (chain b c) := by
  funext i
  simp only [chain, List.length_append, List.append_assoc, Nat.add_assoc]

theorem chain_length (ha : Relocatable entry) (hb : Relocatable cm) (pc : ℕ) :
    (chain entry cm pc).length = (entry 0).length + (cm 0).length := by
  rw [chain, List.length_append, hb.length, ha.length]

/-- An inner installation can be relocated again as part of a larger
image. Both displacements apply to all the original jump targets. -/
theorem nested_placement (outer : Placed P base (image.map (relocate base)))
    (inner : Placed image pc (earlier.map (relocate pc))) :
    Placed P (base + pc) (earlier.map (relocate (base + pc))) := by
  exact (map_relocatable earlier).subsite outer inner

theorem nested_sites (size : earlier.length = 1082)
    (outer : Placed P base (image.map (relocate base)))
    (inner : Placed image pc ((origin earlier).map (relocate pc))) :
    Sites P (base + pc) earlier :=
  body_sites size (nested_placement outer inner)

/-- Switch between an installed, already resolved assembler and its origin. -/
theorem assembler_sites (he : Relocatable entry) (size : (entry 0).length = 1082)
    (site : Placed P pc (body entry pc)) : Sites P pc (entry 0) := by
  rw [(body_relocatable he).origin pc, body_origin] at site
  exact body_sites size site

theorem body_size (he : Relocatable entry) (size : (entry 0).length = 1082) (pc : ℕ) :
    (body entry pc).length = 5013 := by
  rw [body_length, he.length, size]

/-- Install the linked kernel inside the existing uninitialized forest
loop at an arbitrary source PC. Its successor is exactly the backedge. -/
theorem guarded_sites (he : Relocatable entry) (size : (entry 0).length = 1082)
    (site : Placed P (base + pc) ((ForestLoop.code (body entry) pc).map (relocate base))) :
    let start := base + pc
    P[start]? = some (.jmpPos 119 (start + 2)) ∧
    P[start + 1]? = some (.jmpPos 113 (start + 5016)) ∧
    Sites P (start + 2) (entry 0) ∧
    P[start + 5015]? = some (.jmpPos 113 start) ∧
    ForestLoop.donePC (body entry) start = start + 5016 := by
  intro start
  have loc := ForestLoop.sites ((loop_code (body_relocatable he)).placed site)
  have back : ForestLoop.endPC (body entry) start = start + 5015 := by
    rw [ForestLoop.endPC, body_size he size]
  have exit : ForestLoop.donePC (body entry) start = start + 5016 := by
    rw [ForestLoop.donePC, back]
  exact ⟨loc.test, by rw [← exit]; exact loc.leave, assembler_sites he size loc.visit,
    by rw [← back]; exact loc.again, exit⟩

/-- With the actual 87-instruction initializer the 5013 words are at +89.
The backedge and exit are consecutive addresses, even under a second move. -/
theorem initialized_sites (he : Relocatable entry) (size : (entry 0).length = 1082)
    (site : Placed P (base + pc) ((ForestLoop.program (body entry) pc).map (relocate base))) :
    let start := base + pc
    Placed P start (ForestArgs.image start) ∧
    P[start + 87]? = some (.jmpPos 119 (start + 89)) ∧
    P[start + 88]? = some (.jmpPos 113 (start + 5103)) ∧
    Sites P (start + 89) (entry 0) ∧
    P[start + 5102]? = some (.jmpPos 113 (start + 87)) ∧
    start + (ForestLoop.program (body entry) start).length = start + 5103 := by
  intro start
  have labels := program_fetch (body_relocatable he) site
  dsimp only at labels
  rw [body_size he size] at labels
  obtain ⟨init, test, leave, here, back, endp⟩ := labels
  exact ⟨init, test, leave, assembler_sites he size here, back, endp⟩

/-- The main spill wrapper makes the reload the immediate successor of
the installed walk. Neither of the two fixed lists needs patching. -/
theorem main_sites (he : Relocatable entry) (size : (entry 0).length = 1082)
    (site : Placed P base ((wrapped Spill.mainRegs Spill.mainPtr Spill.mainPtr
      (body entry) 0).map (relocate base))) :
    Placed P base Spill.mainSaveCode ∧
    Sites P (base + 78) (entry 0) ∧
    Placed P (base + 5091) Spill.mainRestoreCode ∧
    base + (wrapped Spill.mainRegs Spill.mainPtr Spill.mainPtr (body entry) base).length =
      base + 5169 := by
  have loc := wrapped_sites Spill.mainRegs Spill.mainPtr Spill.mainPtr (body_relocatable he) site
  dsimp only at loc
  rw [Spill.main_length, body_size he size] at loc
  obtain ⟨save, middle, restore, endp⟩ := loc
  exact ⟨save, assembler_sites he size middle, restore, endp⟩

/-- An arbitrary origin image suffices to use the enclosing assembly
lemmas. In particular its first instruction may jump to a later component. -/
theorem mapped_body (earlier : Program) (pc : ℕ) :
    body (fun i => earlier.map (relocate i)) pc = (origin earlier).map (relocate pc) := by
  rw [(body_relocatable (map_relocatable earlier)).origin pc, body_origin, map_zero]

#print axioms chain_assoc
#print axioms chain_length
#print axioms nested_placement
#print axioms nested_sites
#print axioms assembler_sites
#print axioms body_size
#print axioms guarded_sites
#print axioms initialized_sites
#print axioms main_sites
#print axioms mapped_body

end CVPRelease.RelocForest
