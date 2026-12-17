module

public import CVP.Candidates
public import CVP.Recovery
public import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Linarith

/-!
# Deterministic postprocessing of the positive-parameter root table

This is a specification by list contents. The bucket-by-filter definition
specifies which representative is used, without claiming the time bound
of an indexed implementation. It must not be used for auxiliary projection
tables, where different points of one parity class may all be needed.
-/

@[expose] public section
namespace CVP.NearTable

open CVPBase.Distance CVP.Candidates CVP.FixedMoves CVP.MoveGeometry

variable {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (us roots : List (Fin n → ℤ))

def parity (a : Fin n → ℤ) : Fin n → ℤ := fun i => a i % 2

def survivors (cap : ℕ) :=
  roots.filterMap fun c => (correct B t us cap c).1

def inBucket (xs : List (Fin n → ℤ)) (p : Fin n → ℤ) :=
  xs.filter fun a => decide (parity a = p)

def bucketWinner (xs : List (Fin n → ℤ)) (p : Fin n → ℤ) : Option (Fin n → ℤ) :=
  match inBucket xs p with
  | [] => none
  | a :: rest => some (best B t a rest)

def representatives (xs : List (Fin n → ℤ)) :=
  (xs.map parity).dedup.filterMap (bucketWinner B t xs)

/-- The cutoff is computed on the *actual* nonempty table. -/
def trim (δ : ℚ) : List (Fin n → ℤ) → List (Fin n → ℤ)
  | [] => []
  | a :: xs =>
    let threshold := squared B t (best B t a xs) + δ
    (a :: xs).filter fun z => decide (squared B t z ≤ threshold)

def output (cap : ℕ) (δ : ℚ) :=
  trim B t δ (representatives B t (survivors B t us roots cap))

def Near (δ : ℚ) (a : Fin n → ℤ) : Prop :=
  ∀ z, squared B t a ≤ squared B t z + δ

theorem bucket_spec {xs : List (Fin n → ℤ)} {p a : Fin n → ℤ}
    (ha : bucketWinner B t xs p = some a) :
    a ∈ xs ∧ parity a = p ∧
      ∀ z ∈ xs, parity z = p → squared B t a ≤ squared B t z := by
  unfold bucketWinner at ha
  split at ha
  · contradiction
  · next b rest he =>
    obtain rfl := Option.some.inj ha
    have hm := List.mem_of_getElem? (best_spec B t b rest).1
    rw [← he, inBucket, List.mem_filter, decide_eq_true_eq] at hm
    refine ⟨hm.1, hm.2, fun z hz hp => best_le B t b rest z ?_⟩
    rw [← he, inBucket, List.mem_filter, decide_eq_true_eq]
    exact ⟨hz, hp⟩

theorem represented {xs : List (Fin n → ℤ)} {a : Fin n → ℤ} (ha : a ∈ xs) :
    ∃ b ∈ representatives B t xs,
      parity b = parity a ∧ squared B t b ≤ squared B t a := by
  have hm : a ∈ inBucket xs (parity a) := by simp [inBucket, ha]
  obtain ⟨z, hz⟩ : ∃ z, bucketWinner B t xs (parity a) = some z := by
    unfold bucketWinner
    split
    · next he => rw [he] at hm; contradiction
    · exact ⟨_, rfl⟩
  have h := bucket_spec B t hz
  exact ⟨z, List.mem_filterMap.mpr ⟨_, List.mem_dedup.mpr (List.mem_map_of_mem ha), hz⟩,
    h.2.1, h.2.2 a ha rfl⟩

theorem distinct (xs : List (Fin n → ℤ)) :
    ((representatives B t xs).map parity).Nodup := by
  have hid : (representatives B t xs).map parity = (xs.map parity).dedup := by
    unfold representatives
    rw [List.map_filterMap]
    have agree : ∀ p ∈ (xs.map parity).dedup,
        Option.map parity (bucketWinner B t xs p) = some p := by
      intro p hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hp)
      obtain ⟨z, hz, hp', _⟩ := represented B t ha
      obtain ⟨q, _, hq⟩ := List.mem_filterMap.mp hz
      have eq := (bucket_spec B t hq).2.1.symm.trans hp'
      rw [← eq, hq, Option.map_some, (bucket_spec B t hq).2.1]
    exact (List.filterMap_eq_map_iff_forall_eq_some.mpr agree).trans (List.map_id _)
  rw [hid]
  exact List.nodup_dedup _

theorem representatives_subset {xs : List (Fin n → ℤ)} :
    representatives B t xs ⊆ xs := by
  intro a ha
  obtain ⟨_, _, h⟩ := List.mem_filterMap.mp ha
  exact (bucket_spec B t h).1

theorem mem_trim {xs : List (Fin n → ℤ)} {a : Fin n → ℤ} {δ : ℚ}
    (h : ∃ z ∈ xs, Closest B t z) :
    a ∈ trim B t δ xs ↔ a ∈ xs ∧ Near B t δ a := by
  cases xs with
  | nil => simp at h
  | cons b rest =>
    have hb := (closest_iff B t b rest).mpr h
    simp only [trim, List.mem_filter, decide_eq_true_eq]
    exact and_congr_right fun _ => ⟨fun ha z => ha.trans (add_le_add_left (hb z) _),
      fun ha => ha _⟩

end CVP.NearTable
