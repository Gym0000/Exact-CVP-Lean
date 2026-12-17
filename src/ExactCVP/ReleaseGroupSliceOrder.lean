import ExactCVP.ReleaseGroupSlicePlaced

/-!
# From a physical GroupOrder handoff to raw occurrence positions

The reference list below is only a specification. Equality of records need
not identify their origins. Strict order and the length of the whole fiber
pin down the raw positions even for repeated records.
-/

namespace CVPRelease.GroupSlice

open LinftySVP.Algorithm (Memory)
open RSA.RAM.Lib (WordsAt)
open Spec (Coeff)
open Twice (Pair selectPairs)
open TileRows (chosen key)

variable {m n j tab : ℕ} {B : Bases} {s : Memory} {raw : List (Pair n)}
  {f : Fin raw.length → ℕ} {d : Coeff n}

def positions (raw : List (Pair n)) (d : Coeff n) : List (Fin raw.length) :=
  (List.finRange raw.length).filter fun i =>
    (List.finRange n).all fun j => decide (key (raw.get i) j = d j)

theorem mem_positions {i : Fin raw.length} :
    i ∈ positions raw d ↔ key (raw.get i) = d := by
  simp [positions, List.all_eq_true, funext_iff]

theorem positions_strict (raw : List (Pair n)) (d : Coeff n) :
    (positions raw d).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange _).filter _

theorem positions_map (raw : List (Pair n)) (d : Coeff n) :
    (positions raw d).map raw.get = selectPairs raw d := by
  let test := fun p : Pair n => (List.finRange n).all fun j => decide (key p j = d j)
  change ((List.finRange raw.length).filter (test ∘ raw.get)).map raw.get = raw.filter test
  rw [← List.filter_map, List.map_get_finRange]

theorem positions_length (raw : List (Pair n)) (d : Coeff n) :
    (positions raw d).length = (selectPairs raw d).length := by
  rw [← positions_map, List.length_map]

theorem positions_le (raw : List (Pair n)) (d : Coeff n) :
    (positions raw d).length ≤ raw.length :=
  List.length_filter_le .. |>.trans_eq List.length_finRange

theorem positions_unique {is : List (Fin raw.length)} (ord : is.Pairwise (· < ·))
    (all : is.map raw.get = selectPairs raw d) : is = positions raw d := by
  have less : is.toFinset ⊆ (positions raw d).toFinset := by
    intro i hi
    have mem : raw.get i ∈ selectPairs raw d := by
      rw [← all]
      exact List.mem_map_of_mem (List.mem_toFinset.mp hi)
    exact List.mem_toFinset.mpr (mem_positions.mpr (Twice.mem_selectPairs.mp mem).2)
  have strict := positions_strict raw d
  have eq : is.toFinset = (positions raw d).toFinset := by
    apply Finset.eq_of_subset_of_card_le less
    rw [List.toFinset_card_of_nodup strict.nodup, List.toFinset_card_of_nodup ord.nodup,
      positions_length, ← all, List.length_map]
  apply ord.eq_of_mem_iff strict
  intro i
  rw [← List.mem_toFinset, ← List.mem_toFinset, eq]

/-- The only routing evidence used is the prior component's return.
Both descriptor words and the contiguous encoded raw IDs come from
`Handoff.physical`. The descriptor offset is decoded at its actual address. -/
theorem handoff_slice (hand : GroupOrder.Handoff B.sorted tab B.desc raw f s)
    (hj : j < (chosen raw).length) :
    Slice B (chosen raw).length j (offset B j s) (positions raw (chosen raw)[j]) s := by
  obtain ⟨hj', _, start, _, size, words, rows⟩ := hand.physical j hj
  let i := (StableLast.lastIDs f)[j]
  have eq : Pilot.B.ids f (f i) = positions raw (chosen raw)[j] :=
    positions_unique ((List.pairwise_lt_finRange _).filter _) rows
  have off : offset B j s = Slots.home f i := by rw [offset, start, Int.toNat_natCast]
  rw [off, ← eq]
  exact ⟨hj, Slots.multiplicity_pos f i, Slots.home_bound f i, start,
    by rw [eq, positions_length]; exact size, words⟩

/-- The resident stream also has a unique interpretation by the memory-only entry. -/
theorem handoff_decode (hand : GroupOrder.Handoff B.sorted tab B.desc raw f s)
    (hj : j < (chosen raw).length) :
    ∃ h : Valid B raw.length (chosen raw).length j s,
      h.order = positions raw (chosen raw)[j] ∧
      h.order.map raw.get = selectPairs raw (chosen raw)[j] ∧
      lengthAt B j s = (selectPairs raw (chosen raw)[j]).length := by
  have sl := handoff_slice hand hj
  have h := sl.valid
  have eq := (h.unique sl).2
  exact ⟨h, eq, by rw [eq, positions_map], by rw [← h.length, eq, positions_length]⟩

theorem no_group_empty (j : ℕ) : ¬ j < (chosen ([] : List (Pair n))).length := by
  simp [chosen, Twice.keepRows]

theorem no_slice_empty {g j a : ℕ} {is : List (Fin 0)} (h : Slice B g j a is s) : False := by
  have := h.bound
  have := h.positive
  omega

#print axioms positions
#print axioms positions_map
#print axioms positions_unique
#print axioms handoff_slice
#print axioms handoff_decode
#print axioms no_group_empty

end CVPRelease.GroupSlice
