import ExactCVP.ReleaseAuxWalk
import ExactCVP.ReleaseGaussRAMTrace
import ExactCVP.ReleaseLayerOriginal
import ExactCVP.ReleaseFreshBridge
import ExactCVP.ReleaseSpill

/-!
# Moving physical RAM fragments

A kernel takes the address at which its first instruction will be placed.
The law below compares two absolute assemblies, including jumps to labels
outside the instruction list. Placement only constrains in-range fetches.
-/

namespace CVPRelease.RelocForest

open LinftySVP.Algorithm (Program Instr)
open LinftySVP.Algorithm.Structured (fragment Stmt)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open ForestLoop (Kernel)
open GaussRAM (relocate)
open Guest (Placed)

/-- Moving the assembler's starting PC translates precisely the jump targets. -/
def Relocatable (cm : Kernel) : Prop :=
  ∀ base pc, cm (base + pc) = (cm pc).map (relocate base)

/-- The second entry is the physical successor of the first image. -/
def chain (a b : Kernel) (pc : ℕ) : Program :=
  a pc ++ b (pc + (a pc).length)

theorem relocate_zero (i : Instr) : relocate 0 i = i := by
  cases i <;> simp [relocate]

theorem relocate_add (base pc : ℕ) (i : Instr) :
    relocate (base + pc) i = relocate base (relocate pc i) := by
  cases i <;> simp [relocate, Nat.add_assoc]

theorem map_zero (c : Program) : c.map (relocate 0) = c := by
  rw [show relocate 0 = id from funext relocate_zero, List.map_id]

/-- An arbitrary instruction list can serve as the origin, even when it
contains references to a continuation that is yet to be linked. -/
theorem map_relocatable (c : Program) : Relocatable (fun pc => c.map (relocate pc)) := by
  intro base pc
  dsimp only
  rw [List.map_map, show relocate (base + pc) =
    relocate base ∘ relocate pc from funext (relocate_add base pc)]

variable {a b cm : Kernel} {P c : Program} {pc base j : ℕ}

namespace Relocatable

theorem origin (h : Relocatable cm) (pc : ℕ) : cm pc = (cm 0).map (relocate pc) :=
  h pc 0

theorem of_origin (h : ∀ pc, cm pc = (cm 0).map (relocate pc)) : Relocatable cm := by
  intro base pc
  rw [h (base + pc), h pc]
  exact map_relocatable (cm 0) base pc

theorem length_add (h : Relocatable cm) (base pc : ℕ) :
    (cm (base + pc)).length = (cm pc).length := by
  rw [h base pc, List.length_map]

theorem length (h : Relocatable cm) (pc : ℕ) : (cm pc).length = (cm 0).length :=
  h.length_add pc 0

theorem append (ha : Relocatable a) (hb : Relocatable b) :
    Relocatable (fun pc => a pc ++ b pc) := by
  intro base pc
  dsimp only
  rw [ha base pc, hb base pc, List.map_append]

theorem offset (h : Relocatable cm) (k : ℕ) : Relocatable (fun pc => cm (pc + k)) := by
  intro base pc
  dsimp only
  rw [Nat.add_assoc, h base (pc + k)]

theorem after (ha : Relocatable a) (hb : Relocatable b) (k : ℕ) :
    Relocatable (fun pc => a pc ++ b (pc + k)) :=
  ha.append (hb.offset k)

/-- No static size annotation or positivity assumption on either assembler. -/
theorem chain (ha : Relocatable a) (hb : Relocatable b) :
    Relocatable (RelocForest.chain a b) := by
  intro base pc
  unfold RelocForest.chain
  rw [ha.length_add, Nat.add_assoc, hb base (pc + (a pc).length), ha base pc, List.map_append]

theorem placed (h : Relocatable cm)
    (site : Placed P (base + pc) ((cm pc).map (relocate base))) :
    Placed P (base + pc) (cm (base + pc)) := by
  rw [h base pc]
  exact site

theorem installed (h : Relocatable cm) (site : Placed P pc ((cm 0).map (relocate pc))) :
    Placed P pc (cm pc) := by
  rw [h.origin pc]
  exact site

end Relocatable

theorem fragment_relocatable (t : Stmt) : Relocatable (fragment ctl t) :=
  fun base pc => GaussRAM.fragment_shift base t pc

theorem text_relocatable (t : Text) : Relocatable (fun pc => fragment ctl (lowered t) pc) :=
  fragment_relocatable (lowered t)

theorem transfers (xs : List Transfers.Link) : Relocatable (Transfers.program xs) :=
  text_relocatable (block (Transfers.ops xs))

/-- The fixed spill code can also be concatenated as a constant kernel. -/
theorem spill (d : Spill.Direction) (h : Spill.Reg) (rs : List Spill.Reg) :
    Relocatable (fun _ => Spill.image d h rs) := by
  intro base pc
  have eq := GaussRAM.fragment_shift base (lowered (Spill.text d h rs)) pc
  rw [Spill.fixed, Spill.fixed] at eq
  exact eq

/-- A prefix of arbitrary contents and an unrestricted continuation provide
a concrete host for an installation, including an empty image. -/
theorem place_between (before c rest : Program) :
    Placed (before ++ (c ++ rest)) before.length c := by
  intro i hi
  rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

theorem fetch_boundary (before c rest : Program) (i : ℕ) :
    (before ++ (c ++ rest))[before.length + c.length + i]? = rest[i]? := by
  rw [← List.append_assoc, ← List.length_append,
    List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]

theorem fetch_installed (site : Placed P base (c.map (relocate base))) (hj : j < c.length) :
    P[base + j]? = (c)[j]?.map (relocate base) := by
  rw [site j (by rwa [List.length_map]), List.getElem?_map]

theorem fetch_op {i : Instr} (site : Placed P base (c.map (relocate base)))
    (read : (c)[j]? = some i) : P[base + j]? = some (relocate base i) := by
  have hj := (List.getElem?_eq_some_iff.mp read).choose
  rw [fetch_installed site hj, read]
  rfl

/-- Transport a subfragment of the origin image into the *same* host.
For zero-length subfragments the conclusion is vacuous at any index. -/
theorem subsite {d : Program} (site : Placed P base (c.map (relocate base)))
    (inside : Placed c pc d) : Placed P (base + pc) (d.map (relocate base)) := by
  intro i hi
  rw [List.length_map] at hi
  have valid : pc + i < c.length := by
    by_contra! bad
    have eq := inside i hi
    rw [List.getElem?_eq_none bad, List.getElem?_eq_getElem hi] at eq
    contradiction
  rw [Nat.add_assoc, fetch_installed site valid, inside i hi, List.getElem?_map]

theorem Relocatable.subsite (h : Relocatable cm)
    (site : Placed P base (c.map (relocate base))) (inside : Placed c pc (cm pc)) :
    Placed P (base + pc) (cm (base + pc)) :=
  h.placed (RelocForest.subsite site inside)

/-- Both parts of a length-based link are physically present. -/
theorem chain_sites (ha : Relocatable a) (hb : Relocatable b)
    (site : Placed P base ((chain a b 0).map (relocate base))) :
    Placed P base (a base) ∧
    Placed P (base + (a 0).length) (b (base + (a 0).length)) := by
  have all := (ha.chain hb).installed site
  unfold chain at all
  rw [ha.length base] at all
  exact ⟨Compile.placed_left all, by
    have tail := Compile.placed_right all
    rwa [ha.length base] at tail⟩

#print axioms GaussRAM.relocate
#print axioms AuxPublish.program
#print axioms AuxChart.program
#print axioms ForestSwitch.program
#print axioms AuxWalk.program
#print axioms LayerTables.original
#print axioms Relocatable
#print axioms chain
#print axioms relocate_zero
#print axioms relocate_add
#print axioms map_zero
#print axioms map_relocatable
#print axioms Relocatable.origin
#print axioms Relocatable.of_origin
#print axioms Relocatable.length_add
#print axioms Relocatable.length
#print axioms Relocatable.append
#print axioms Relocatable.offset
#print axioms Relocatable.after
#print axioms Relocatable.chain
#print axioms Relocatable.placed
#print axioms Relocatable.installed
#print axioms fragment_relocatable
#print axioms text_relocatable
#print axioms transfers
#print axioms spill
#print axioms place_between
#print axioms fetch_boundary
#print axioms fetch_installed
#print axioms fetch_op
#print axioms subsite
#print axioms Relocatable.subsite
#print axioms chain_sites

end CVPRelease.RelocForest
