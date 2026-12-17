import ExactCVP.ReleaseCleanListBuckets

/-!
# A streaming reducer for grouped occurrences

The caller can use any order on parity classes. Occurrences within each
class must keep their original order. One right-to-left pass on this
grouped stream touches only the open slot and the current row. All other
slots have already been finalized.
-/

namespace CVPRelease.CleanList

open Spec

variable {p n : ℕ}

/-- If the head key occurs again in the tail, it occurs immediately.
The condition applies recursively to each suffix. -/
def Grouped : List (Row n) → Prop
  | [] => True
  | x :: xs =>
    (tag x ∈ xs.map tag → ∃ y ys, xs = y :: ys ∧ tag y = tag x) ∧ Grouped xs

/-- A layout contract on occurrences, so dropping or permuting repeated
equal-score rows cannot pass unnoticed when their IDs differ. -/
structure StableSlices (xs ys : List (Row n)) : Prop where
  grouped : Grouped ys
  preserved : ∀ k, slice k ys = slice k xs

variable (A : Basis p n) (t : Fin p → ℚ)

/-- Continue the open slot at the head or start the next slice. -/
def push (x : Row n) : List (Slot n) → List (Slot n)
  | [] => [single A t x]
  | b :: bs =>
    if matchesKey (tag x) b.last then extend A t x b :: bs
    else single A t x :: b :: bs

/-- Reduce contiguous slices in a single pass, without table lookups. -/
def scan (ys : List (Row n)) : List (Slot n) := ys.foldr (push A t) []

theorem scan_cons (x : Row n) (xs : List (Row n)) :
    scan A t (x :: xs) = push A t x (scan A t xs) := rfl

theorem scan_head (x : Row n) (xs : List (Row n)) :
    ∃ b bs, scan A t (x :: xs) = b :: bs ∧ tag b.last = tag x := by
  rw [scan_cons]
  cases scan A t xs with
  | nil => exact ⟨_, _, rfl, rfl⟩
  | cons b bs =>
    rw [push]
    split
    · next h => exact ⟨_, _, rfl, by rw [extend_last]; exact (matchesKey_iff _ _).mp h⟩
    · exact ⟨_, _, rfl, rfl⟩

private theorem map_update_miss (x : Row n) (bs : List (Slot n))
    (h : tag x ∉ bs.map (fun s => tag s.last)) :
    bs.map (update A t x) = bs := by
  refine Eq.trans ?_ (List.map_id bs)
  apply List.map_congr_left
  intro b hb
  have ne : tag b.last ≠ tag x := fun e => h (List.mem_map.mpr ⟨b, hb, e⟩)
  simp only [update, matchesKey_iff, ne, ↓reduceIte, id_eq]

/-- On grouped input, every update of a previously seen key is at the
head. The output agrees with the full ordered specification, including IDs. -/
theorem scan_eq {ys : List (Row n)} (h : Grouped ys) :
    scan A t ys = slotSpec A t ys := by
  induction ys with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨front, tail⟩ := h
    specialize ih tail
    rw [scan_cons]
    by_cases hit : tag x ∈ xs.map tag
    · obtain ⟨y, ys, rfl, hy⟩ := front hit
      obtain ⟨b, bs, eq, hb⟩ := scan_head A t y ys
      have k : tag b.last = tag x := hb.trans hy
      have keys := slotSpec_keys A t (y :: ys)
      rw [← ih, eq, List.map_cons, k] at keys
      have nd := List.nodup_dedup ((y :: ys).map tag)
      rw [← keys, List.nodup_cons] at nd
      rw [slotSpec_hit A t x _ hit, ← ih, eq, List.map_cons, map_update_miss A t x bs nd.1]
      simp only [push, update, matchesKey_iff, k, ↓reduceIte]
    · rw [slotSpec_miss A t x xs hit, ih]
      have miss : tag x ∉ (slotSpec A t xs).map (fun s => tag s.last) := by
        rw [slotSpec_keys, List.mem_dedup]
        exact hit
      cases eq : slotSpec A t xs with
      | nil => rfl
      | cons b bs =>
        have ne : tag b.last ≠ tag x := by
          rw [eq, List.map_cons, List.mem_cons] at miss
          exact fun e => miss (.inl e.symm)
        simp only [push, matchesKey_iff, ne, ↓reduceIte]

variable {xs ys : List (Row n)}

/-- A sorter may certify its layout using just a permutation, contiguous
classes and increasing IDs inside equal keys. -/
theorem StableSlices.of_perm (inc : xs.Pairwise (fun x y => x.2 < y.2))
    (perm : ys.Perm xs) (groups : Grouped ys)
    (ties : ys.Pairwise (fun x y => tag x = tag y → x.2 < y.2)) :
    StableSlices xs ys := by
  refine ⟨groups, fun k => ?_⟩
  have ordered : (slice k ys).Pairwise (fun x y => x.2 < y.2) := by
    apply List.pairwise_filter.mpr
    exact ties.imp fun {x y} h hx hy =>
      h (((matchesKey_iff k x).mp hx).trans ((matchesKey_iff k y).mp hy).symm)
  exact (perm.filter (matchesKey k)).eq_of_pairwise
    (fun _ _ _ _ h h' => False.elim (lt_asymm h h')) ordered (inc.filter _)

theorem StableSlices.keys (layout : StableSlices xs ys) :
    (ys.map tag).dedup.Perm (xs.map tag).dedup := by
  refine (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (List.nodup_dedup _)).mpr ?_
  intro k
  rw [List.mem_dedup, List.mem_dedup]
  exact not_iff_not.mp (by rw [← slice_empty, ← slice_empty, layout.preserved])

/-- The grouped pass computes precisely the right slots, up to class order. -/
theorem scan_perm (layout : StableSlices xs ys) :
    (scan A t ys).Perm (slotSpec A t xs) := by
  rw [scan_eq A t layout.grouped]
  simp only [slotSpec, TableRows.distinct_eq, layout.preserved]
  exact layout.keys.filterMap _

/-- Every nonempty original slice has a unique output slot. Its last and
winning IDs are certified against the original stable slice. -/
theorem scan_slice (layout : StableSlices xs ys) {k : Coeff n} (hk : k ∈ xs.map tag) :
    ∃! b, b ∈ scan A t ys ∧ tag b.last = k ∧
      (slice k xs).getLast? = some b.last ∧ First A t (slice k xs) b.winner ∧
      b.value = CVPBase.Distance.squared A t b.winner.1 := by
  obtain ⟨b, hb⟩ := slice_summary A t hk
  have mem : b ∈ slotSpec A t xs := by
    rw [slotSpec, TableRows.distinct_eq]
    exact List.mem_filterMap.mpr ⟨k, List.mem_dedup.mpr hk, hb⟩
  have last := summarize_last A t (slice k xs)
  rw [hb, Option.map_some] at last
  have key := (summary_key A t hb).2
  have first := summarize_first A t hb
  have perm := scan_perm A t layout
  refine ⟨b, ⟨perm.mem_iff.mpr mem, key, last.symm, first.2, first.1⟩, ?_⟩
  intro c hc
  have nd : ((slotSpec A t xs).map (fun s => tag s.last)).Nodup := by
    rw [slotSpec_keys]
    exact List.nodup_dedup _
  exact List.inj_on_of_nodup_map nd (perm.mem_iff.mp hc.1) mem (hc.2.1.trans key.symm)

#print axioms push
#print axioms scan
#print axioms scan_cons
#print axioms scan_head
#print axioms map_update_miss
#print axioms scan_eq
#print axioms StableSlices.of_perm
#print axioms StableSlices.keys
#print axioms scan_perm
#print axioms scan_slice

end CVPRelease.CleanList
