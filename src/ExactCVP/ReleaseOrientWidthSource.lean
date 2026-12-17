import ExactCVP.ReleaseOrient

/-!
# Sources of the orientation search

The bucket join keeps occurrences. Filtering by a label and then keeping
one representative per integer row can only remove source pairs. The two
lists of representatives need not agree.
-/

namespace CVPRelease.OrientWidth

open Spec Twice TileRows
open CVP.Recombination (Draw)

variable {m n k l : ℕ} {d x : Coeff n} {xs ys : List (Coeff n)}
    {ps raw : List (Pair n)} {φ : Draw l n}

theorem zero_bits : Fits k (0 : Coeff n) := by
  intro i
  exact Nat.zero_le _

theorem bitLift_bits (hk : 1 ≤ k) (w : Fin n → Bool) : Fits k (ActualTags.bitLift w) := by
  intro j
  rcases ActualTags.bitLift_binary w j with z | o
  · rw [z]
    exact Nat.zero_le _
  · rw [o]
    exact hk

/-- Each label digit, including a remainder from a negative difference,
takes at most one magnitude bit. This applies even before deduplication. -/
theorem key_bits (p : Pair n) : Fits 1 (TileRows.key p) := by
  intro j
  apply Nat.size_le.mpr
  unfold TileRows.key label
  omega

theorem chosen_bits (hd : d ∈ chosen raw) : Fits 1 d := by
  obtain ⟨a, b, _, rfl⟩ := mem_chosen.mp hd
  exact key_bits (a, b)

/-- Bound the integer dot product before the binary split. -/
theorem hashDot_bits (hx : Fits k x) (φ : Draw l n) (i : Fin l) :
    (hashDot φ x i).natAbs.size ≤ n.size + k := by
  rw [hashDot, ← List.sum_eq_foldr, List.sum_ofFn]
  apply CVPBase.Distance.sum_size
  intro j
  have lt : (φ.1 i j).val < 2 := ZMod.val_lt _
  have digit : (φ.1 i j).val = 0 ∨ (φ.1 i j).val = 1 := by omega
  rcases digit with e | e
  · rw [Int.ofNat_eq_natCast, e, Nat.cast_zero, zero_mul]
    exact Nat.zero_le _
  · rw [Int.ofNat_eq_natCast, e, Nat.cast_one, one_mul]
    exact hx j

/-- The right bucket key also adds the offset before taking the remainder. -/
theorem hashOffset_bits (hx : Fits k x) (φ : Draw l n) (i : Fin l) :
    (hashDot φ x i + Int.ofNat (φ.2 i).val).natAbs.size ≤ n.size + k + 1 := by
  have dot := Nat.size_le.mp (hashDot_bits hx φ i)
  have lt : (φ.2 i).val < 2 := ZMod.val_lt _
  apply Nat.size_le.mpr
  rw [Int.ofNat_eq_natCast, pow_succ]
  omega

/-- This inclusion uses only the two membership clauses of the join.
It applies to arbitrary draws, including one with no hash rows. -/
theorem hashPairs_subset (φ : Draw l n) (xs : List (Coeff n)) :
    hashPairs φ xs ⊆ xs.product xs := by
  rintro ⟨a, b⟩ hp
  obtain ⟨ha, hb, _⟩ := (mem_hashPairsWith id φ xs a b).mp hp
  exact List.mem_product.mpr ⟨ha, hb⟩

/-- Extending the raw stream preserves occupancy of every previous key.
No order or multiplicity relation on the lists is needed. -/
theorem chosen_subset (sub : ps ⊆ raw) : chosen ps ⊆ chosen raw := by
  intro d hd
  obtain ⟨a, b, hab, eq⟩ := mem_chosen.mp hd
  exact mem_chosen.mpr ⟨a, b, sub hab, eq⟩

theorem hash_chosen_subset (φ : Draw l n) (xs : List (Coeff n)) :
    chosen (hashPairs φ xs) ⊆ chosen (xs.product xs) :=
  chosen_subset (hashPairs_subset φ xs)

/-- The affine matching test depends only on the label. This description
uses the original integer coordinates and also holds with repeated rows. -/
theorem mem_hashPairs_iff (φ : Draw l n) (xs : List (Coeff n)) (a b : Coeff n) :
    (a, b) ∈ hashPairs φ xs ↔ a ∈ xs ∧ b ∈ xs ∧
      φ.1.mulVec (fun j => (label a b j : ZMod 2)) = φ.2 := by
  have digits : (fun j => (label a b j : ZMod 2)) =
      (fun j => (a j : ZMod 2)) - (fun j => (b j : ZMod 2)) := by
    funext j
    rw [Pi.sub_apply, label]
    exact (ZMod.intCast_mod (a j - b j) 2).trans (Int.cast_sub ..)
  rw [hashPairs, mem_hashPairsWith, digits, Matrix.mulVec_sub, sub_eq_iff_eq_add']
  rfl

/-- Exact membership in the subset of occupied labels, without any
injectivity assumption on the basis or the input list. -/
theorem mem_hash_chosen_iff :
    d ∈ chosen (hashPairs φ xs) ↔ d ∈ chosen (xs.product xs) ∧
      φ.1.mulVec (fun j => (d j : ZMod 2)) = φ.2 := by
  constructor
  · intro hd
    refine ⟨hash_chosen_subset φ xs hd, ?_⟩
    obtain ⟨a, b, hp, rfl⟩ := mem_chosen.mp hd
    exact ((mem_hashPairs_iff ..).mp hp).2.2
  · rintro ⟨hd, hit⟩
    obtain ⟨a, b, hp, rfl⟩ := mem_chosen.mp hd
    obtain ⟨ha, hb⟩ := List.mem_product.mp hp
    exact mem_chosen.mpr ⟨a, b, (mem_hashPairs_iff ..).mpr ⟨ha, hb, hit⟩, rfl⟩

/-- An occupied label retains its entire group in the sense of membership.
The two enumerations can have different orders. -/
theorem mem_selected_iff (hd : d ∈ chosen (hashPairs φ xs)) (p : Pair n) :
    p ∈ selectPairs (hashPairs φ xs) d ↔ p ∈ pairs xs d := by
  obtain ⟨a, b⟩ := p
  rw [mem_selectPairs, mem_hashPairs_iff, mem_pairs]
  constructor
  · rintro ⟨⟨ha, hb, _⟩, eq⟩
    exact ⟨ha, hb, eq⟩
  · rintro ⟨ha, hb, rfl⟩
    exact ⟨⟨ha, hb, (mem_hash_chosen_iff.mp hd).2⟩, rfl⟩

/-- In particular, every endpoint of every selected pair is an input
coefficient, without any geometric or distinctness condition. -/
theorem selected_subset (φ : Draw l n) (xs : List (Coeff n)) (d : Coeff n) :
    selectPairs (hashPairs φ xs) d ⊆ xs.product xs :=
  fun _ hp => hashPairs_subset φ xs (mem_selectPairs.mp hp).1

/-- The two retained pairs can come from different positions in the
source list. The last coordinate is read directly from the other list. -/
theorem rectangle_payloads (C : Cleared m n) (h : Coeff n) (ps : List (Pair n))
    (ys : List (Coeff n)) (hu hv hw) :
    let R := C.rectangle h ps ys hu hv hw
    (∀ i, R.midPair i ∈ ps) ∧ (∀ j, R.diffPair j ∈ ps) ∧ (∀ a, R.other a ∈ ys) :=
  ⟨fun i => keepRows_subset (C.midRow h) ps (List.get_mem _ i),
    fun j => keepRows_subset C.diffRow ps (List.get_mem _ j), List.get_mem ys⟩

/-- A width bound on the input lists transfers to the retained payloads
whenever both endpoints of each pair come from the first list. -/
theorem rectangle_sourceBits (C : Cleared m n) (h : Coeff n)
    (sub : ps ⊆ xs.product xs) (hx : ∀ a ∈ xs, Fits k a) (hy : ∀ b ∈ ys, Fits k b)
    (hu hv hw) : (C.rectangle h ps ys hu hv hw).SourceBits k := by
  have pair (p : Pair n) (hp : p ∈ ps) : Fits k p.1 ∧ Fits k p.2 := by
    obtain ⟨ha, hb⟩ := List.mem_product.mp (sub hp)
    exact ⟨hx _ ha, hx _ hb⟩
  obtain ⟨mid, diff, other⟩ := rectangle_payloads C h ps ys hu hv hw
  exact ⟨fun i => pair _ (mid i), fun j => pair _ (diff j), fun r => hy _ (other r)⟩

/-- Source certificate for the precise rectangle in a key visit. -/
theorem selected_sourceBits (C : Cleared m n) (h : Coeff n) (φ : Draw l n) (d : Coeff n)
    (hx : ∀ a ∈ xs, Fits k a) (hy : ∀ b ∈ ys, Fits k b) :
    let ps := selectPairs (hashPairs φ xs) d
    ∀ hu hv hw, (C.rectangle h ps ys hu hv hw).SourceBits k :=
  rectangle_sourceBits C h (selected_subset φ xs d) hx hy

#print axioms zero_bits
#print axioms bitLift_bits
#print axioms key_bits
#print axioms chosen_bits
#print axioms hashDot_bits
#print axioms hashOffset_bits
#print axioms hashPairs_subset
#print axioms chosen_subset
#print axioms hash_chosen_subset
#print axioms mem_hashPairs_iff
#print axioms mem_hash_chosen_iff
#print axioms mem_selected_iff
#print axioms selected_subset
#print axioms rectangle_payloads
#print axioms rectangle_sourceBits
#print axioms selected_sourceBits

end CVPRelease.OrientWidth
