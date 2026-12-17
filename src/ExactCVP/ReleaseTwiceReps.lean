import ExactCVP.ReleaseTwiceLists

/-!
# Independent integer representatives for one group

This reference operation keeps the last source of each distinct scaled
row. A pair need not survive in both lists. Each coordinate table still
represents every value it did before deduplication.
-/

namespace CVPRelease.Twice

open Spec

variable {m n : ℕ} {α : Type}

/-- Select representatives by integer row equality while retaining the source data. -/
def keepRows (f : α → Fin m → ℤ) (xs : List α) : List α :=
  xs.foldr (fun x ys =>
    if ys.any (fun y => (List.finRange m).all fun i => decide (f y i = f x i))
    then ys else x :: ys) []

theorem keepRows_subset (f : α → Fin m → ℤ) (xs : List α) :
    keepRows f xs ⊆ xs := by
  induction xs with
  | nil => exact List.Subset.refl _
  | cons x xs ih =>
    unfold keepRows at *
    rw [List.foldr_cons]
    split
    · exact List.subset_cons_of_subset _ ih
    · exact List.cons_subset_cons _ ih

theorem map_keepRows (f : α → Fin m → ℤ) (xs : List α) :
    (keepRows f xs).map f = (xs.map f).dedup := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have found :
        ((keepRows f xs).any fun y => (List.finRange m).all fun i => decide (f y i = f x i)) =
            true ↔ f x ∈ xs.map f := by
      rw [← List.mem_dedup, ← ih]
      simp [List.all_eq_true, funext_iff]
    rw [List.map_cons, keepRows, List.foldr_cons]
    unfold keepRows at found ih
    split
    · rename_i yes
      rw [List.dedup_cons_of_mem (found.mp yes), ih]
    · rename_i no
      rw [List.dedup_cons_of_notMem (mt found.mpr no), List.map_cons, ih]

theorem keepRows_cover (f : α → Fin m → ℤ) {xs : List α} {x : α} (hx : x ∈ xs) :
    ∃ i, f ((keepRows f xs).get i) = f x := by
  have member : f x ∈ (keepRows f xs).map f := by
    rw [map_keepRows, List.mem_dedup]
    exact List.mem_map_of_mem hx
  obtain ⟨y, hy, eq⟩ := List.mem_map.mp member
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hy
  exact ⟨i, eq⟩

theorem keepRows_unique (f : α → Fin m → ℤ) (xs : List α) :
    ((keepRows f xs).map f).Nodup := by
  rw [map_keepRows]
  exact List.nodup_dedup _

theorem keepRows_pos (f : α → Fin m → ℤ) {xs : List α} {x : α} (hx : x ∈ xs) :
    0 < (keepRows f xs).length := by
  obtain ⟨i, _⟩ := keepRows_cover f hx
  exact lt_of_le_of_lt (Nat.zero_le i.val) i.isLt

namespace Cleared

variable (C : Cleared m n) (h : Coeff n)

def midRow (p : Pair n) := C.W' h p.1 p.2
def diffRow (p : Pair n) := C.Z' p.1 p.2

/-- The two tables are deduplicated independently using their integer rows.
The second-list indices are left untouched. -/
def rectangle (ps : List (Pair n)) (ys : List (Coeff n))
    (hu : 0 < (keepRows (C.midRow h) ps).length)
    (hv : 0 < (keepRows C.diffRow ps).length) (hw : 0 < ys.length) :
    Tables n (keepRows (C.midRow h) ps).length (keepRows C.diffRow ps).length ys.length :=
  ⟨(keepRows (C.midRow h) ps).get, (keepRows C.diffRow ps).get, ys.get, hu, hv, hw⟩

theorem rectangle_compatible {ps : List (Pair n)} {ys : List (Coeff n)} {d : Coeff n}
    (labels : ∀ p ∈ ps, label p.1 p.2 = d)
    (hu : 0 < (keepRows (C.midRow h) ps).length)
    (hv : 0 < (keepRows C.diffRow ps).length) (hw : 0 < ys.length) :
    (C.rectangle h ps ys hu hv hw).Compatible := by
  intro i j
  exact (labels _ (keepRows_subset (C.midRow h) ps (List.get_mem _ i))).trans
    (labels _ (keepRows_subset C.diffRow ps (List.get_mem _ j))).symm

end Cleared

#print axioms keepRows
#print axioms map_keepRows
#print axioms keepRows_cover
#print axioms keepRows_unique
#print axioms Cleared.midRow
#print axioms Cleared.diffRow
#print axioms Cleared.rectangle
#print axioms Cleared.rectangle_compatible

end CVPRelease.Twice
