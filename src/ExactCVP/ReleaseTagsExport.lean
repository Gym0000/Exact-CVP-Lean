import ExactCVP.ReleaseTagsStores
import ExactCVP.ReleaseTagsTrace

/-!
# A deterministic continuation of export and erasure

The midpoint is the live state immediately after erasure. Its surviving
authorization and output are read by the gate. This interface starts with
an arbitrary, possibly dirty host carrying the actual guest image.
-/

namespace CVPRelease.Tags

open Guest
open LinftySVP.Algorithm (Program Memory State)

variable {P : Program} {s v t : State} {F out pc cap d : ℕ} {g : Memory}
  {xs : List ℕ} {ys : List Bool}

/-- The exporter, eraser and scan are consecutive in the same program. -/
def exportCode (pc : ℕ) : Program := Export.fullCode pc ++ code (pc+31)

theorem export_length (pc : ℕ) : (exportCode pc).length = 53 := rfl

theorem placed_export (pre post : Program) :
    Placed (pre ++ exportCode pre.length ++ post) pre.length (exportCode pre.length) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem after_release (r : Export.Released P F out pc cap g xs s v)
    (pl : Placed P (pc+31) (code (pc+31))) :
    ∃ t, Returned P F out (pc+31) cap xs.length g v t := by
  obtain ⟨w, mid, _, _⟩ := r.midpoint
  have dst := mid.retained.dst
  have limit := mid.retained.limit
  have low := mid.retained.low
  have room := mid.retained.room
  have original (i : ℕ) (hi : i < 220) : v.mem i = w.mem i :=
    (r.frame i (by omega) (by omega) (by omega)).trans
      (mid.frame i (by omega) (by omega) (by omega)).symm
  exact run_tags r.path.live r.stop pl r.regs.1 ((original _ (by decide)).trans dst)
    ((original _ (by decide)).trans limit) (by omega) room r.result r.clean

def exportSteps (cap j : ℕ) (g : Memory) :=
  Export.fullSteps cap j (g 0) + steps (count cap j g)

def exportCost (F out pc cap : ℕ) (g : Memory) (xs : List ℕ) :=
  Export.fullCost F out pc cap g xs +
    bill out (pc+31) (count cap xs.length g) g (if Export.Valid cap xs.length (g 0) then 1 else 0)

structure Exported (P : Program) (F out pc cap : ℕ) (g : Memory) (xs : List ℕ)
    (s t : State) : Prop where
  path : Clear.Path P s t (exportSteps cap xs.length g) (exportCost F out pc cap g xs)
    (Export.fullWrites F out cap xs ∪ writes)
  stop : t.pc = pc + (exportCode pc).length
  middle : ∃ v, Export.Released P F out pc cap g xs s v ∧
    Returned P F out (pc+31) cap xs.length g v t
  frame : Export.OutputFrame F out cap s.mem t.mem
  clean : Clean F t.mem
  regs : Regs F 0 t.mem
  time : t.time ≤ s.time + Export.fullBudget F pc cap g xs +
    budget F (pc+31) (count cap xs.length g) g

theorem run_export (live : s.halted = false) (start : s.pc = pc)
    (pl : Placed P pc (exportCode pc)) (input : Export.Input F out cap g xs s.mem) :
    ∃ t, Exported P F out pc cap g xs s t := by
  unfold exportCode at pl
  obtain ⟨v, first⟩ := Export.run_export_clear live start (Address.placed_left pl)
    input.regs input.image input.dst input.limit input.low input.room
  obtain ⟨t, gate⟩ := after_release first (Address.placed_right pl)
  have path := (first.path.enlarge (D := Export.fullWrites F out cap xs ∪ writes)
    Finset.subset_union_left).join (gate.path.toPath.enlarge Finset.subset_union_right)
  rw [first.result.status] at path
  have keep := gate.saved
  refine ⟨t, path, gate.stop, ⟨v, first, gate⟩, ?_, gate.clean, ?_, ?_⟩
  · intro i hi own away
    exact (keep.frame i hi own).trans (first.frame i hi own away)
  · exact ⟨gate.base, (keep.below _ (by decide)).trans first.regs.2.1,
      (keep.below _ (by decide)).trans first.regs.2.2⟩
  · exact gate.time.trans (Nat.add_le_add_right first.time _)

theorem Exported.ready (r : Exported P F out pc cap g xs s t)
    (stored : Spec.Stores g (true :: ys)) (fits : (true :: ys).length ≤ cap) :
    Ready out t.mem ys := by
  obtain ⟨_, first, gate⟩ := r.middle
  obtain ⟨auth, here⟩ := first.stores stored fits
  exact gate.toRaw.ready auth (by rw [gate.saved.view]; exact here)

theorem Exported.answer (r : Exported P F out pc cap g xs s t) {z : Spec.Coeff d}
    (stored : Spec.Stores g (Spec.answer z)) (fits : (Spec.answer z).length ≤ cap) :
    Ready out t.mem (CVPBase.Encoding.encode (List.ofFn z)) :=
  r.ready stored fits

theorem Exported.accept_iff (r : Exported P F out pc cap g xs s t) :
    t.mem 225 = 1 ↔ ∃ ys, Spec.Stores g (true :: ys) ∧ (true :: ys).length ≤ cap := by
  obtain ⟨_, _, gate⟩ := r.middle
  constructor
  · intro ok
    obtain ⟨ys, stored, fits, _⟩ := gate.guest_iff.mp ok
    exact ⟨ys, stored, fits⟩
  · rintro ⟨ys, stored, fits⟩
    exact (r.ready stored fits).accepted

#print axioms exportCode
#print axioms run_export
#print axioms Exported.answer

end CVPRelease.Tags
