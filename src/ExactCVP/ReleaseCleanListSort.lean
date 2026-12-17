import ExactCVP.ReleaseCleanListScan

/-!
# Stable sorting and restoration by last ID

The comparison sort here is an executable witness for the layout contract.
The reduction theorem also accepts a different implementation of either
sort. It requires equality of the ordered slices before the scan and a
permutation in increasing last-ID order afterwards.
-/

namespace CVPRelease.CleanList

open Spec CVP

variable {p n : ℕ}

/-- Lexicographic parity order using the concrete decidable lexicographic
relation on lists of integers. All equal keys compare in both directions. -/
abbrev byTag (x y : Row n) : Prop :=
  ¬ List.Lex (fun a b : ℤ => a < b) (List.ofFn (tag y)) (List.ofFn (tag x))

theorem byTag_iff (x y : Row n) :
    byTag x y ↔ List.ofFn (tag x) ≤ List.ofFn (tag y) := by
  rw [byTag, List.lex_lt, not_lt]

def sortByTag (xs : List (Row n)) : List (Row n) := xs.insertionSort byTag

theorem sortByTag_sorted (xs : List (Row n)) : (sortByTag xs).Pairwise byTag := by
  have h := List.map_insertionSort byTag (· ≤ ·) (fun x => List.ofFn (tag x)) xs
    (fun x _ y _ => byTag_iff x y)
  have ordered := List.pairwise_insertionSort (· ≤ ·) (xs.map fun x => List.ofFn (tag x))
  rw [← h, List.pairwise_map] at ordered
  exact ordered.imp fun {_ _} hle => (byTag_iff _ _).mpr hle

theorem grouped_of_sorted {xs : List (Row n)} (sorted : xs.Pairwise byTag) :
    Grouped xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp sorted
    refine ⟨fun hit => ?_, ih rest⟩
    cases xs with
    | nil => simp at hit
    | cons y ys =>
      refine ⟨y, ys, rfl, List.ofFn_inj.mp (le_antisymm ?_ ((byTag_iff _ _).mp
        (first y List.mem_cons_self)))⟩
      obtain ⟨z, hz, eq⟩ := List.mem_map.mp hit
      rw [← eq]
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_rfl
      · exact (byTag_iff _ _).mp ((List.pairwise_cons.mp rest).1 z hz)

/-- Stability is an equality of ordered occurrence lists for every key,
including keys absent from the stream. -/
theorem sortByTag_stable (xs : List (Row n)) : StableSlices xs (sortByTag xs) := by
  refine ⟨grouped_of_sorted (sortByTag_sorted xs), fun k => ?_⟩
  have ordered : (slice k xs).Pairwise byTag := by
    apply List.pairwise_filter.mpr
    apply List.pairwise_of_forall
    intro x y hx hy
    rw [byTag_iff, (matchesKey_iff _ _).mp hx, (matchesKey_iff _ _).mp hy]
  have sub : (slice k xs).Sublist (sortByTag xs) :=
    List.sublist_insertionSort ordered List.filter_sublist
  have keep := sub.filter (matchesKey k)
  have fixed : (slice k xs).filter (matchesKey k) = slice k xs :=
    List.filter_eq_self.mpr fun _ hx => (List.mem_filter.mp hx).2
  rw [fixed] at keep
  have perm := (List.perm_insertionSort byTag xs).filter (matchesKey k)
  exact (keep.eq_of_length perm.length_eq.symm).symm

/-- Sort completed slots on the last ID. Sorting by the winner would
interchange classes when a winner occurs long before its final duplicate. -/
def restore (bs : List (Slot n)) : List (Slot n) :=
  bs.insertionSort (fun a b => a.last.2 ≤ b.last.2)

theorem restore_sorted (bs : List (Slot n)) :
    (restore bs).Pairwise (fun a b => a.last.2 ≤ b.last.2) := by
  rw [← List.pairwise_map (f := fun s : Slot n => s.last.2) (R := (· ≤ ·)), restore,
    List.map_insertionSort _ (· ≤ ·) _ _ (fun _ _ _ _ => Iff.rfl)]
  exact List.pairwise_insertionSort _ _

theorem zipIdx_strict (xs : List (Coeff n)) (start : ℕ) :
    (xs.zipIdx start).Pairwise (fun x y => x.2 < y.2) := by
  rw [← List.pairwise_map (f := Prod.snd) (R := (· < ·)), List.zipIdx_map_snd]
  exact List.pairwise_lt_range' 1

variable (A : Basis p n) (t : Fin p → ℚ) {xs ys : List (Row n)}

/-- Interface to both sorting stages. IDs may start at any offset and
may have gaps. No uniqueness of coefficients or scores is assumed. -/
theorem ordered_scan_eq (inc : xs.Pairwise (fun x y => x.2 < y.2))
    (layout : StableSlices xs ys) {bs : List (Slot n)} (perm : bs.Perm (scan A t ys))
    (ordered : bs.Pairwise (fun a b => a.last.2 ≤ b.last.2)) :
    bs = buckets A t xs := by
  rw [buckets_eq]
  have same := perm.trans (scan_perm A t layout)
  have strict : (slotSpec A t xs).Pairwise (fun a b => a.last.2 < b.last.2) :=
    (List.pairwise_map (f := Slot.last) (R := fun x y : Row n => x.2 < y.2)).mp
      (inc.sublist (slotSpec_last A t xs))
  have unique : ((slotSpec A t xs).map (fun s => s.last.2)).Nodup :=
    ((List.pairwise_map (f := fun s : Slot n => s.last.2) (R := (· < ·))).mpr strict).nodup
  refine same.eq_of_pairwise ?_ ordered (strict.imp fun h => h.le)
  intro b c hb hc le ge
  exact List.inj_on_of_nodup_map unique (same.mem_iff.mp hb) hc (le_antisymm le ge)

theorem restore_scan (inc : xs.Pairwise (fun x y => x.2 < y.2))
    (layout : StableSlices xs ys) :
    restore (scan A t ys) = buckets A t xs :=
  ordered_scan_eq A t inc layout (List.perm_insertionSort _ _) (restore_sorted _)

/-- An executable alternative to the association list, with the same
last occurrence and first minimizing occurrence for every class. -/
def sortedBuckets (xs : List (Coeff n)) : List (Slot n) :=
  restore (scan A t (sortByTag xs.zipIdx))

theorem sortedBuckets_eq (xs : List (Coeff n)) :
    sortedBuckets A t xs = buckets A t xs.zipIdx :=
  restore_scan A t (zipIdx_strict xs 0) (sortByTag_stable _)

theorem sortedBuckets_rows (xs : List (Coeff n)) :
    (sortedBuckets A t xs).map (fun b => b.winner.1) = NearTable.representatives A t xs := by
  rw [sortedBuckets_eq, buckets_rows]

#print axioms byTag
#print axioms sortByTag
#print axioms restore
#print axioms sortedBuckets
#print axioms byTag_iff
#print axioms sortByTag_sorted
#print axioms grouped_of_sorted
#print axioms sortByTag_stable
#print axioms restore_sorted
#print axioms zipIdx_strict
#print axioms ordered_scan_eq
#print axioms restore_scan
#print axioms sortedBuckets_eq
#print axioms sortedBuckets_rows

end CVPRelease.CleanList
