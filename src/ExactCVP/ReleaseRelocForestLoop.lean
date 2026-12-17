import ExactCVP.ReleaseRelocForestCore

/-!
# Absolute labels of the forest loop

The return is one instruction beyond the backedge. The body is allowed
to have length zero, in which case its entry is the backedge itself.
-/

namespace CVPRelease.RelocForest

open LinftySVP.Algorithm (Program)
open GaussRAM (relocate)
open Guest (Placed)
open ForestLoop (Kernel endPC donePC)

variable {cm pre : Kernel} {pc base : ℕ} {P : Program}

/-- A label is expressed in the coordinate system of the assembled kernel. -/
def Label (addr : ℕ → ℕ) : Prop :=
  ∀ base pc, addr (base + pc) = base + addr pc

namespace Label

variable {addr : ℕ → ℕ}

theorem entry : Label id := fun _ _ => rfl

theorem add (h : Label addr) (n : ℕ) : Label (fun pc => addr pc + n) := by
  intro base pc
  exact (congrArg (· + n) (h base pc)).trans (Nat.add_assoc ..)

theorem fixed (n : ℕ) : Label (fun pc => pc + n) := entry.add n

/-- Take the first address after a kernel assembled at a moving label. -/
theorem next (h : Label addr) (hc : Relocatable cm) :
    Label (fun pc => addr pc + (cm (addr pc)).length) := by
  intro base pc
  dsimp only
  rw [h base pc, hc.length_add, Nat.add_assoc]

theorem jump (h : Label addr) (r : ℕ) :
    Relocatable (fun pc => [.jmpPos r (addr pc)]) := by
  intro base pc
  dsimp only
  rw [h base pc]
  rfl

end Label

theorem Relocatable.at_label {addr : ℕ → ℕ} (h : Relocatable cm) (l : Label addr) :
    Relocatable (fun pc => cm (addr pc)) := by
  intro base pc
  dsimp only
  rw [l base pc, h base (addr pc)]

theorem loop_end (h : Relocatable cm) : Label (endPC cm) := (Label.fixed 2).next h

theorem loop_done (h : Relocatable cm) : Label (donePC cm) := (loop_end h).add 1

theorem loop_guard (h : Relocatable cm) : Relocatable (ForestLoop.guard cm) :=
  ((Label.fixed 2).jump 119).append ((loop_done h).jump 113)

theorem loop_code (h : Relocatable cm) : Relocatable (ForestLoop.code cm) :=
  (loop_guard h).append ((h.offset 2).append (Label.entry.jump 113))

theorem forest_args : Relocatable ForestArgs.image := text_relocatable ForestArgs.text

theorem loop_program (h : Relocatable cm) : Relocatable (ForestLoop.program cm) :=
  forest_args.after (loop_code h) 87

/-- The concrete initializer occupies exactly the space used by the linker. -/
theorem program_eq_chain (cm : Kernel) :
    ForestLoop.program cm = chain ForestArgs.image (ForestLoop.code cm) := by
  funext pc
  rw [ForestLoop.program, chain, ForestArgs.image_length]

/-- Placement of a loop after an arbitrary relocatable prologue, using
the actual length of that prologue at the origin. -/
theorem prefixed_sites (hp : Relocatable pre) (hc : Relocatable cm)
    (site : Placed P base ((chain pre (ForestLoop.code cm) 0).map (relocate base))) :
    Placed P base (pre base) ∧ ForestLoop.Sites P cm (base + (pre 0).length) := by
  obtain ⟨first, rest⟩ := chain_sites hp (loop_code hc) site
  exact ⟨first, ForestLoop.sites rest⟩

theorem loop_sites (site : Placed P pc (ForestLoop.program cm pc)) :
    Placed P pc (ForestArgs.image pc) ∧ ForestLoop.Sites P cm (pc + 87) := by
  unfold ForestLoop.program at site
  have rest := Compile.placed_right site
  rw [ForestArgs.image_length] at rest
  exact ⟨Compile.placed_left site, ForestLoop.sites rest⟩

/-- A map of code already assembled at an arbitrary PC gives the translated
entry test, exit test, kernel and backedge, all in the same program. -/
theorem code_fetch (hc : Relocatable cm)
    (site : Placed P (base + pc) ((ForestLoop.code cm pc).map (relocate base))) :
    P[base + pc]? = some (.jmpPos 119 (base + (pc + 2))) ∧
    P[base + (pc + 1)]? = some (.jmpPos 113 (base + donePC cm pc)) ∧
    Placed P (base + (pc + 2)) (cm (base + (pc + 2))) ∧
    P[base + endPC cm pc]? = some (.jmpPos 113 (base + pc)) := by
  have loc := ForestLoop.sites ((loop_code hc).placed site)
  rw [← loop_done hc base pc, ← loop_end hc base pc,
    ← Nat.add_assoc base pc 2, ← Nat.add_assoc base pc 1]
  exact ⟨loc.test, loc.leave, loc.visit, loc.again⟩

theorem loop_boundaries (hc : Relocatable cm) (pc : ℕ) :
    endPC cm (pc + 87) = pc + 89 + (cm 0).length ∧
    donePC cm (pc + 87) = pc + 90 + (cm 0).length ∧
    pc + (ForestLoop.program cm pc).length = pc + 90 + (cm 0).length := by
  rw [ForestLoop.program_length, donePC, endPC, hc.length (pc + 87 + 2)]
  omega

/-- Physical labels of the initialized loop, including the external exit.
The exit address is a label, with no condition on what the caller put there. -/
theorem program_fetch (hc : Relocatable cm)
    (site : Placed P (base + pc) ((ForestLoop.program cm pc).map (relocate base))) :
    let entry := base + pc
    let n := (cm 0).length
    Placed P entry (ForestArgs.image entry) ∧
    P[entry + 87]? = some (.jmpPos 119 (entry + 89)) ∧
    P[entry + 88]? = some (.jmpPos 113 (entry + 90 + n)) ∧
    Placed P (entry + 89) (cm (entry + 89)) ∧
    P[entry + 89 + n]? = some (.jmpPos 113 (entry + 87)) ∧
    entry + (ForestLoop.program cm entry).length = entry + 90 + n := by
  intro entry n
  obtain ⟨init, loc⟩ := loop_sites ((loop_program hc).placed site)
  obtain ⟨back, exit, len⟩ := loop_boundaries hc entry
  rw [← back, ← exit]
  exact ⟨init, loc.test, loc.leave, loc.visit, loc.again, len.trans exit.symm⟩

/-- A wrapper can save and restore a fixed register bank around any
assembler. Both spill images fall through, so their words stay fixed. -/
def wrapped (rs : List Spill.Reg) (src dst : Spill.Reg) (cm : Kernel) : Kernel :=
  chain (fun _ => Spill.saveCode rs src)
    (chain cm (fun _ => Spill.restoreCode rs dst))

theorem wrapped_relocatable (rs : List Spill.Reg) (src dst : Spill.Reg) (hc : Relocatable cm) :
    Relocatable (wrapped rs src dst cm) :=
  (spill .save src rs).chain (hc.chain (spill .restore dst rs))

theorem wrapped_sites (rs : List Spill.Reg) (src dst : Spill.Reg) (hc : Relocatable cm)
    (site : Placed P base ((wrapped rs src dst cm 0).map (relocate base))) :
    let entry := base + 3 * rs.length
    let finish := entry + (cm 0).length
    Placed P base (Spill.saveCode rs src) ∧ Placed P entry (cm entry) ∧
    Placed P finish (Spill.restoreCode rs dst) ∧
    base + (wrapped rs src dst cm base).length = finish + 3 * rs.length := by
  intro entry finish
  have all := (wrapped_relocatable rs src dst hc).installed site
  have save : (Spill.saveCode rs src).length = 3 * rs.length := Spill.image_length ..
  have restore : (Spill.restoreCode rs dst).length = 3 * rs.length := Spill.image_length ..
  unfold wrapped chain at all
  rw [save] at all
  have mid := Compile.placed_right all
  rw [save] at mid
  have last := Compile.placed_right mid
  rw [hc.length entry] at last
  refine ⟨Compile.placed_left all, Compile.placed_left mid, last, ?_⟩
  rw [wrapped, chain, List.length_append, save, chain, List.length_append, restore,
    hc.length entry, ← Nat.add_assoc, ← Nat.add_assoc]

#print axioms ForestLoop.code
#print axioms ForestLoop.program
#print axioms ForestArgs.image
#print axioms Spill.image
#print axioms wrapped
#print axioms Label
#print axioms Label.entry
#print axioms Label.add
#print axioms Label.fixed
#print axioms Label.next
#print axioms Label.jump
#print axioms Relocatable.at_label
#print axioms loop_end
#print axioms loop_done
#print axioms loop_guard
#print axioms loop_code
#print axioms forest_args
#print axioms loop_program
#print axioms program_eq_chain
#print axioms prefixed_sites
#print axioms loop_sites
#print axioms code_fetch
#print axioms loop_boundaries
#print axioms program_fetch
#print axioms wrapped_relocatable
#print axioms wrapped_sites

end CVPRelease.RelocForest
