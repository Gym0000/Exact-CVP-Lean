import ExactCVP.ReleaseCleanListSlice

/-!
# Ordered bucket semantics and an association list implementation

The specification enumerates keys by last occurrence, then looks at one
stable slice per key. The fold visits the input stream once, right to left.
For each row it searches the association list and, on a hit, updates the
matching slot. No constant-time lookup or other machine cost is assumed.
-/

namespace CVPRelease.CleanList

open Spec CVP

variable {p n : ℕ} (A : Basis p n) (t : Fin p → ℚ)

/-- Specify both IDs and the cached score of each representative in output order. -/
def slotSpec (xs : List (Row n)) : List (Slot n) :=
  (TableRows.distinct (xs.map tag)).filterMap fun k => summarize A t (slice k xs)

theorem slice_summary {xs : List (Row n)} {k : Coeff n} (h : k ∈ xs.map tag) :
    ∃ s, summarize A t (slice k xs) = some s := by
  cases e : summarize A t (slice k xs) with
  | none => exact False.elim ((slice_empty.mp ((summarize_none A t _).mp e)) h)
  | some s => exact ⟨s, rfl⟩

theorem summary_key {xs : List (Row n)} {k : Coeff n} {s : Slot n}
    (h : summarize A t (slice k xs) = some s) :
    s.last ∈ xs ∧ tag s.last = k := by
  have eq := summarize_last A t (slice k xs)
  rw [h, Option.map_some] at eq
  exact mem_slice.mp (List.mem_of_getLast? eq.symm)

theorem slotSpec_keys (xs : List (Row n)) :
    (slotSpec A t xs).map (fun s => tag s.last) = (xs.map tag).dedup := by
  rw [slotSpec, TableRows.distinct_eq, List.map_filterMap]
  refine Eq.trans ?_ (List.map_id ((xs.map tag).dedup))
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro k hk
  obtain ⟨s, hs⟩ := slice_summary A t (List.mem_dedup.mp hk)
  rw [hs, Option.map_some, (summary_key A t hs).2]
  rfl

theorem slotSpec_rows (xs : List (Row n)) :
    (slotSpec A t xs).map (fun s => s.winner.1) =
      NearTable.representatives A t (xs.map Prod.fst) := by
  simp only [slotSpec, TableRows.distinct_eq, List.map_filterMap, summarize_bucket,
    NearTable.representatives, List.map_map, Function.comp_def]
  rfl

/-- Reading the last occurrences in output order gives a sublist of the
input. Thus increasing last IDs recover the required order. -/
theorem slotSpec_last (xs : List (Row n)) :
    ((slotSpec A t xs).map Slot.last).Sublist xs := by
  simp only [slotSpec, TableRows.distinct_eq, List.map_filterMap, summarize_last]
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    have same : ((xs.map tag).dedup.filterMap fun k => (slice k (x :: xs)).getLast?) =
        ((xs.map tag).dedup.filterMap fun k => (slice k xs).getLast?) := by
      apply List.filterMap_congr
      intro k hk
      rw [slice_cons]
      split
      · exact List.getLast?_cons_of_ne_nil (mt slice_empty.mp (not_not.mpr (List.mem_dedup.mp hk)))
      · rfl
    rw [List.map_cons]
    by_cases h : tag x ∈ xs.map tag
    · rw [List.dedup_cons_of_mem h, same]
      exact ih.cons x
    · rw [List.dedup_cons_of_notMem h, List.filterMap_cons, same, slice_cons,
        ite_eq_left rfl, slice_empty.mpr h]
      exact ih.cons_cons x

/-- An association list update changes the winner only at the matching key. -/
def update (x : Row n) (s : Slot n) : Slot n :=
  if matchesKey (tag x) s.last then extend A t x s else s

theorem slotSpec_hit (x : Row n) (xs : List (Row n)) (h : tag x ∈ xs.map tag) :
    slotSpec A t (x :: xs) = (slotSpec A t xs).map (update A t x) := by
  simp only [slotSpec, TableRows.distinct_eq, List.map_cons, List.dedup_cons_of_mem h,
    List.map_filterMap]
  apply List.filterMap_congr
  intro k hk
  obtain ⟨s, hs⟩ := slice_summary A t (List.mem_dedup.mp hk)
  have he := (summary_key A t hs).2
  by_cases e : tag x = k
  · simp only [slice_cons, e, ↓reduceIte, summarize, hs, Option.map_some, update,
      matchesKey_iff, he]
  · simp only [slice_cons, e, ↓reduceIte, hs, Option.map_some, update, matchesKey_iff,
      he, Ne.symm e]

theorem slotSpec_miss (x : Row n) (xs : List (Row n)) (h : tag x ∉ xs.map tag) :
    slotSpec A t (x :: xs) = single A t x :: slotSpec A t xs := by
  simp only [slotSpec, TableRows.distinct_eq, List.map_cons, List.dedup_cons_of_notMem h,
    List.filterMap_cons, slice_cons, ↓reduceIte, slice_empty.mpr h]
  change single A t x :: _ = _
  congr 1
  apply List.filterMap_congr
  intro k hk
  have ne : tag x ≠ k := fun e => h (e ▸ List.mem_dedup.mp hk)
  simp only [ne, ↓reduceIte]

/-- Right-to-left update on an arbitrary, possibly interleaved stream. -/
def insertRow (x : Row n) (bs : List (Slot n)) : List (Slot n) :=
  if bs.any (fun s => matchesKey (tag x) s.last) then bs.map (update A t x)
  else single A t x :: bs

def buckets (xs : List (Row n)) : List (Slot n) := xs.foldr (insertRow A t) []

theorem buckets_eq (xs : List (Row n)) : buckets A t xs = slotSpec A t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change insertRow A t x (buckets A t xs) = _
    rw [ih, insertRow]
    have test : (slotSpec A t xs).any (fun s => matchesKey (tag x) s.last) = true ↔
        tag x ∈ xs.map tag := by
      rw [← List.mem_dedup, ← slotSpec_keys A t]
      simp only [List.any_eq_true, List.mem_map, matchesKey_iff]
    split
    · next h => exact (slotSpec_hit A t x xs (test.mp h)).symm
    · next h => exact (slotSpec_miss A t x xs (mt test.mpr h)).symm

theorem buckets_rows (xs : List (Coeff n)) :
    (buckets A t xs.zipIdx).map (fun s => s.winner.1) = NearTable.representatives A t xs := by
  rw [buckets_eq, slotSpec_rows, List.zipIdx_map_fst]

#print axioms slotSpec
#print axioms update
#print axioms insertRow
#print axioms buckets
#print axioms slice_summary
#print axioms summary_key
#print axioms slotSpec_keys
#print axioms slotSpec_rows
#print axioms slotSpec_last
#print axioms slotSpec_hit
#print axioms slotSpec_miss
#print axioms buckets_eq
#print axioms buckets_rows

end CVPRelease.CleanList
