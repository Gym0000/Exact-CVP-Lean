import ExactCVP.ReleaseCleanListSort

/-!
# Sorting IDs, scanning parity slices and gathering winners

Only IDs are permuted by the first sort. The scan loads one current row
at a time and the final sort uses pairs of natural numbers. A list lookup
is just one possible reader. Its cost is not modeled here.
-/

namespace CVPRelease.CleanList

open Spec CVP CVPBase.Distance

variable {p n : ℕ} (read : ℕ → Coeff n)

/-- Attach the source ID when reading a row. -/
def load (i : ℕ) : Row n := (read i, i)

def sortIds (ids : List ℕ) : List ℕ :=
  ids.insertionSort (fun i j => byTag (load read i) (load read j))

theorem sortIds_eq (ids : List ℕ) :
    (sortIds read ids).map (load read) = sortByTag (ids.map (load read)) :=
  List.map_insertionSort _ _ _ _ (fun _ _ _ _ => Iff.rfl)

theorem sortIds_stable (ids : List ℕ) :
    StableSlices (ids.map (load read)) ((sortIds read ids).map (load read)) := by
  rw [sortIds_eq]
  exact sortByTag_stable _

/-- Total list reader. Every ID used in the final gather is in bounds. -/
def readRow (xs : List (Coeff n)) (i : ℕ) : Coeff n :=
  Tiny.lookup (fun _ => 0) i xs

theorem readRow_eq {xs : List (Coeff n)} {x : Row n} (h : x ∈ xs.zipIdx) :
    readRow xs x.2 = x.1 := by
  rw [readRow, Tiny.lookup_eq, List.mem_zipIdx_iff_getElem?.mp h]
  rfl

theorem load_range (xs : List (Coeff n)) :
    (List.range xs.length).map (load (readRow xs)) = xs.zipIdx := by
  refine List.ext_getElem (by simp) ?_
  intro i hi hj
  have h : i < xs.length := by simpa using hj
  rw [List.getElem_map, List.getElem_range, List.getElem_zipIdx, Nat.zero_add, load,
    readRow, Tiny.lookup_eq, List.getElem?_eq_getElem h]
  rfl

/-- Project to (last ID, winning ID) before restoring output order. -/
def idPair (s : Slot n) : ℕ × ℕ := (s.last.2, s.winner.2)

variable (A : Basis p n) (t : Fin p → ℚ)

/-- Single-pass reducer with an explicit indexed reader. -/
def scanIds (get : ℕ → Coeff n) (ids : List ℕ) : List (Slot n) :=
  ids.foldr (fun i bs => push A t (load get i) bs) []

theorem scanIds_eq (get : ℕ → Coeff n) (ids : List ℕ) :
    scanIds A t get ids = scan A t (ids.map (load get)) := by
  rw [scan, List.foldr_map]
  rfl

/-- Sort and scan the IDs of the supplied stream. No enumeration of the
ambient set of parity vectors is needed, even at rank zero. -/
def selectIds (xs : List (Coeff n)) : List (ℕ × ℕ) :=
  let get := readRow xs
  let ids := sortIds get (List.range xs.length)
  let pairs := (scanIds A t get ids).map idPair
  pairs.insertionSort (fun i j => i.1 ≤ j.1)

theorem selectIds_eq (xs : List (Coeff n)) :
    selectIds A t xs = (slotSpec A t xs.zipIdx).map idPair := by
  rw [← buckets_eq, ← sortedBuckets_eq, sortedBuckets, restore,
    List.map_insertionSort (fun a b : Slot n => a.last.2 ≤ b.last.2)
      (fun i j : ℕ × ℕ => i.1 ≤ j.1) idPair _ (fun _ _ _ _ => Iff.rfl)]
  simp only [selectIds, scanIds_eq, sortIds_eq, load_range]

theorem selectIds_ordered (xs : List (Coeff n)) :
    (selectIds A t xs).Pairwise (fun a b => a.1 < b.1) := by
  rw [selectIds_eq, List.pairwise_map]
  exact (List.pairwise_map (f := Slot.last) (R := fun x y : Row n => x.2 < y.2)).mp
    ((zipIdx_strict xs 0).sublist (slotSpec_last A t xs.zipIdx))

theorem slot_mem {xs : List (Row n)} {s : Slot n} (h : s ∈ slotSpec A t xs) :
    s.last ∈ xs ∧ s.winner ∈ xs ∧ tag s.last = tag s.winner ∧
      summarize A t (slice (tag s.last) xs) = some s := by
  obtain ⟨k, _, hs⟩ := List.mem_filterMap.mp h
  obtain ⟨hl, key⟩ := summary_key A t hs
  obtain ⟨_, hw, _⟩ := (summarize_first A t hs).2
  obtain ⟨hm, kt⟩ := mem_slice.mp (List.mem_of_getElem? hw)
  exact ⟨hl, hm, key.trans kt.symm, by rwa [key]⟩

private theorem id_mono {xs : List (Row n)} (inc : xs.Pairwise (fun x y => x.2 < y.2))
    {i j : ℕ} {x y : Row n} (hx : xs[i]? = some x) (hy : xs[j]? = some y)
    (le : i ≤ j) : x.2 ≤ y.2 := by
  rcases le.eq_or_lt with rfl | lt
  · rw [Option.some.inj (hx.symm.trans hy)]
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hy
  exact (List.pairwise_iff_getElem.mp inc i j hi hj lt).le

/-- Both IDs name actual rows. The first is the largest ID of that
parity. The second is the least ID among *all* its minimum-score rows. -/
theorem selectIds_spec {xs : List (Coeff n)} {i j : ℕ} (h : (i, j) ∈ selectIds A t xs) :
    ∃ x y, xs[i]? = some x ∧ xs[j]? = some y ∧ NearTable.parity x = NearTable.parity y ∧
      ∀ (k : ℕ) (z : Coeff n), xs[k]? = some z → NearTable.parity z = NearTable.parity x →
        k ≤ i ∧ squared A t y ≤ squared A t z ∧ (squared A t y = squared A t z → j ≤ k) := by
  rw [selectIds_eq] at h
  obtain ⟨s, hs, eq⟩ := List.mem_map.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  obtain ⟨hl, hw, key, summary⟩ := slot_mem A t hs
  refine ⟨s.last.1, s.winner.1, List.mem_zipIdx_iff_getElem?.mp hl,
    List.mem_zipIdx_iff_getElem?.mp hw, key, ?_⟩
  intro k z hz hk
  let zs := slice (tag s.last) xs.zipIdx
  have mem : (z, k) ∈ zs := mem_slice.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr hz, hk⟩
  have inc : zs.Pairwise (fun a b => a.2 < b.2) := (zipIdx_strict xs 0).filter _
  obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp mem
  have last : zs[zs.length - 1]? = some s.last := by
    rw [← List.getLast?_eq_getElem?, ← summarize_last A t zs, show summarize A t zs = some s from summary]
    rfl
  have bound : r < zs.length := (List.getElem?_eq_some_iff.mp hr).choose
  obtain ⟨w, found, best⟩ := (summarize_first A t summary).2
  obtain ⟨le, tie⟩ := best r (z, k) hr
  exact ⟨id_mono inc hr last (by omega), le, fun e => id_mono inc found hr (tie e)⟩

/-- All and only the observed parities, in last occurrence order. -/
theorem selectIds_keys (xs : List (Coeff n)) :
    (selectIds A t xs).map (fun ij => NearTable.parity (readRow xs ij.1)) =
      TableRows.distinct (xs.map NearTable.parity) := by
  rw [selectIds_eq, List.map_map, TableRows.distinct_eq]
  have eq := slotSpec_keys A t xs.zipIdx
  have tags : xs.zipIdx.map tag = xs.map NearTable.parity := by
    rw [show tag = NearTable.parity ∘ (Prod.fst : Row n → Coeff n) from rfl,
      ← List.map_map, List.zipIdx_map_fst]
  rw [tags] at eq
  refine Eq.trans ?_ eq
  apply List.map_congr_left
  intro s hs
  exact congrArg NearTable.parity (readRow_eq (slot_mem A t hs).1)

/-- Gather only the winners, using the order supplied by the last IDs. -/
def gather (xs : List (Coeff n)) : List (Coeff n) :=
  (selectIds A t xs).map fun ij => readRow xs ij.2

theorem gather_eq (xs : List (Coeff n)) :
    gather A t xs = NearTable.representatives A t xs := by
  rw [gather, selectIds_eq, List.map_map, ← buckets_rows A t xs, buckets_eq]
  apply List.map_congr_left
  intro s hs
  exact readRow_eq (slot_mem A t hs).2.1

#print axioms load
#print axioms sortIds
#print axioms readRow
#print axioms idPair
#print axioms scanIds
#print axioms selectIds
#print axioms gather
#print axioms sortIds_eq
#print axioms sortIds_stable
#print axioms readRow_eq
#print axioms load_range
#print axioms scanIds_eq
#print axioms selectIds_eq
#print axioms selectIds_ordered
#print axioms slot_mem
#print axioms id_mono
#print axioms selectIds_spec
#print axioms selectIds_keys
#print axioms gather_eq

end CVPRelease.CleanList
