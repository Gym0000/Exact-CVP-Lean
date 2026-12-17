import ExactCVP.Base
import ExactCVP.MatchMath
import CVP.BucketLookup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-!
# From the Boolean bucket scan to CVP selection

The scan counts ordered positions. Only the enumeration of the original
table is bijective. Neither parity digits nor their hashes need be distinct.
-/

namespace Pilot.Connecting

open Finset CVP.BinaryFiber CVP.Recombination CVP.CompatibleBuckets

variable {u n k : ℕ}

section Encoding

/-- Read the unique representative of a binary coordinate as a Boolean. -/
def bitBool : Bit ≃ Bool where
  toFun b := decide (b.val = 1)
  invFun b := (b.toNat : Bit)
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

theorem bitBool_toNat : ∀ b : Bit, (bitBool b).toNat = b.val := by decide

def boolVec : (Fin n → Bit) ≃ (Fin n → Bool) :=
  (Equiv.refl (Fin n)).arrowCongr bitBool

def boolMatrix : Maps k n ≃ (Fin k → Fin n → Bool) :=
  Matrix.of.symm.trans ((Equiv.refl (Fin k)).arrowCongr boolVec)

/-- Reducing the natural-number sum of products modulo two computes the
field dot product, including the empty row. -/
theorem dot_eq (row x : Fin n → Bit) :
    B.dot (boolVec row) (boolVec x) = bitBool (dotProduct row x) := by
  have h : ((∑ j, (bitBool (row j)).toNat * (bitBool (x j)).toNat : ℕ) : Bit) =
      dotProduct row x := by
    simp only [dotProduct, Nat.cast_sum, Nat.cast_mul, bitBool_toNat, ZMod.natCast_zmod_val]
  change decide ((∑ j, (bitBool (row j)).toNat * (bitBool (x j)).toNat) % 2 = 1) =
    decide ((dotProduct row x).val = 1)
  rw [← h, ZMod.val_natCast]

theorem pack_map (xs : List Bit) :
    B.pack (xs.map bitBool) = xs.foldl (fun a b => 2 * a + b.val) 0 := by
  simp only [B.pack, List.foldl_map, bitBool_toNat]

theorem mask_eq_bitsBE (η : Fin k → Bit) :
    B.mask (boolVec η) = bitsBE η := by
  change B.pack (List.ofFn (bitBool ∘ η)) = bitsBE η
  rw [← List.map_ofFn]
  exact pack_map _

theorem hash_eq_bitsBE (A : Maps k n) (x : Fin n → Bit) :
    B.hash (boolMatrix A) (boolVec x) = bitsBE (A.mulVec x) := by
  rw [← mask_eq_bitsBE]
  exact congrArg B.mask (funext fun i => dot_eq (A i) x)

/-- The xor on the right table implements the common affine offset. -/
theorem xor_hash_eq_bitsBE (A : Maps k n) (x : Fin n → Bit) (η : Fin k → Bit) :
    Nat.xor (B.hash (boolMatrix A) (boolVec x)) (B.mask (boolVec η)) =
      bitsBE (A.mulVec x + η) := by
  rw [hash_eq_bitsBE, mask_eq_bitsBE, bitsBE_add]
  rfl

theorem mask_lt (η : Fin k → Bool) : B.mask η < 2 ^ k := by
  obtain ⟨z, rfl⟩ := boolVec.surjective η
  rw [mask_eq_bitsBE]
  exact bitsBE_lt z

theorem hash_lt (a : Fin k → Fin n → Bool) (x : Fin n → Bool) :
    B.hash a x < 2 ^ k :=
  mask_lt (fun j => B.dot (a j) x)

theorem xor_hash_lt (a : Fin k → Fin n → Bool) (x : Fin n → Bool) (η : Fin k → Bool) :
    Nat.xor (B.hash a x) (B.mask η) < 2 ^ k :=
  Nat.xor_lt_two_pow (hash_lt a x) (mask_lt η)

/-- The integer and vector tests agree for every pair of positions, even
when the table has repeated rows. -/
theorem mem_pairs_hash_iff (A : Maps k n) (η : Fin k → Bit) (x : Fin u → Fin n → Bit)
    (i j : Fin u) :
    let f := fun a => B.hash (boolMatrix A) (boolVec (x a))
    (i, j) ∈ B.pairs (2 ^ k) f (fun a => Nat.xor (f a) (B.mask (boolVec η))) ↔
      A.mulVec (x i) = A.mulVec (x j) + η := by
  intro f
  simp only [f, hash_eq_bitsBE, mask_eq_bitsBE]
  exact Pilot.mem_pairs_bitsBE (fun a => A.mulVec (x a)) η i j

theorem cost_hash_eq_card (A : Maps k n) (η : Fin k → Bit) (x : Fin u → Fin n → Bit) :
    let f := fun a => B.hash (boolMatrix A) (boolVec (x a))
    B.cost (2 ^ k) f (fun a => Nat.xor (f a) (B.mask (boolVec η))) =
      #(univ.filter fun p : Fin u × Fin u => A.mulVec (x p.1) = A.mulVec (x p.2) + η) := by
  intro f
  simp only [f, hash_eq_bitsBE, mask_eq_bitsBE]
  exact Pilot.cost_bitsBE_eq_card_filter (fun a => A.mulVec (x a)) η

end Encoding

/-- Transport an arbitrary test on ordered pairs along the enumeration.
The inverse uses the table entries themselves, so no test outcome is deduplicated. -/
theorem card_filter_positions {α : Type*} {U : Finset α} (I : Fin u ≃ ↥U)
    (P : α → α → Prop) [DecidableRel P] :
    #(univ.filter fun p : Fin u × Fin u => P (I p.1).val (I p.2).val) =
      #((U ×ˢ U).filter fun p => P p.1 p.2) := by
  refine Finset.card_bij (fun p _ => ((I p.1).val, (I p.2).val)) ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(I p.1).property, (I p.2).property⟩,
      (mem_filter.mp hp).2⟩
  · intro p _ q _ h
    exact Prod.ext (I.injective (Subtype.ext (congrArg Prod.fst h)))
      (I.injective (Subtype.ext (congrArg Prod.snd h)))
  · rintro ⟨x, y⟩ h
    obtain ⟨hxy, hP⟩ := mem_filter.mp h
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    obtain ⟨i, hi⟩ := I.surjective ⟨x, hx⟩
    obtain ⟨j, hj⟩ := I.surjective ⟨y, hy⟩
    refine ⟨(i, j), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simpa only [hi, hj] using hP
    · simp only [hi, hj]

section Lookup

variable {E : Type*} [NormedAddCommGroup E]
  {L : AddSubgroup E} {U : Finset E} {u₀ : E}
  (e : L ≃+ (Fin n → ℤ)) (I : Fin u ≃ ↥U) (tr : ∀ p ∈ U, p - u₀ ∈ L)

/-- The row at position `i` is the coordinate parity of the translated entry. -/
def coords (i : Fin u) : Fin n → Bit :=
  digits L e ⟨(I i).val - u₀, tr _ (I i).property⟩

def table (i : Fin u) : Fin n → Bool :=
  boolVec (coords e I tr i)

theorem lookupKey_eq (φ : Draw k n) (i : Fin u) :
    lookupKey e u₀ φ (I i).val = φ.1.mulVec (coords e I tr i) := by
  rw [lookupKey, dite_eq_left (tr _ (I i).property)]
  rfl

theorem hash_table (φ : Draw k n) (i : Fin u) :
    B.hash (boolMatrix φ.1) (table e I tr i) = bitsBE (lookupKey e u₀ φ (I i).val) := by
  rw [lookupKey_eq e I tr]
  exact hash_eq_bitsBE _ _

/-- The scan over the entire integer range charges exactly the occupied
left buckets in the CVP lookup formula. -/
theorem cost_eq_lookup (φ : Draw k n) :
    let f := fun a => B.hash (boolMatrix φ.1) (table e I tr a)
    let F := lookupKey e u₀ φ
    B.cost (2 ^ k) f (fun a => Nat.xor (f a) (B.mask (boolVec φ.2))) =
      ∑ c ∈ active U F, #(U.filter fun x => F x = c) *
        #(U.filter fun y => F y + φ.2 = c) := by
  classical
  intro f F
  rw [← card_filter_eq_sum U F (fun y => F y + φ.2),
    ← card_filter_positions I (fun x y => F x = F y + φ.2)]
  simp only [F, lookupKey_eq e I tr]
  exact cost_hash_eq_card φ.1 φ.2 (coords e I tr)

variable [InnerProductSpace ℝ E]

/-- Pointwise correctness for the actual ordered output positions. -/
theorem mem_pairs_iff_selected (φ : Draw k n) (i j : Fin u) :
    let f := fun a => B.hash (boolMatrix φ.1) (table e I tr a)
    (i, j) ∈ B.pairs (2 ^ k) f (fun a => Nat.xor (f a) (B.mask (boolVec φ.2))) ↔
      tag L (I i).val (I j).val ∈ selected L e U φ := by
  rw [bucket_iff e tr (I i).property (I j).property φ]
  exact mem_pairs_hash_iff φ.1 φ.2 (coords e I tr) i j

/-- The Boolean scan visits exactly the total size of the selected CVP groups. -/
theorem cost_eq_selected (φ : Draw k n) :
    let f := fun a => B.hash (boolMatrix φ.1) (table e I tr a)
    B.cost (2 ^ k) f (fun a => Nat.xor (f a) (B.mask (boolVec φ.2))) =
      ∑ l ∈ selected L e U φ, #(group L U l) := by
  classical
  exact (cost_eq_lookup e I tr φ).trans (lookup_count e φ tr)

open scoped Classical in
/-- Count positions with a given label in the output list itself. A selected
label retains every pair in its group, even if several pairs share a key. -/
theorem length_filter_tag (φ : Draw k n) (l : E ⧸ L) :
    let f := fun a => B.hash (boolMatrix φ.1) (table e I tr a)
    let hits := B.pairs (2 ^ k) f (fun a => Nat.xor (f a) (B.mask (boolVec φ.2)))
    (hits.filter fun p => decide (tag L (I p.1).val (I p.2).val = l)).length =
      if l ∈ selected L e U φ then #(group L U l) else 0 := by
  intro f hits
  have hn : hits.Nodup := Pilot.nodup_pairs (2 ^ k) f (fun a => Nat.xor (f a) (B.mask (boolVec φ.2)))
  rw [← List.toFinset_card_of_nodup (hn.filter _)]
  by_cases hl : l ∈ selected L e U φ
  · simp only [hl, ↓reduceIte]
    refine Eq.trans ?_ (card_filter_positions I (fun x y => tag L x y = l))
    apply congrArg card
    ext ⟨i, j⟩
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_filter, mem_univ,
      true_and]
    exact and_iff_right_of_imp fun h => (mem_pairs_iff_selected e I tr φ i j).mpr (h.symm ▸ hl)
  · simp only [hl, ↓reduceIte, card_eq_zero]
    apply eq_empty_of_forall_notMem
    rintro ⟨i, j⟩ h
    obtain ⟨hp, he⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
    exact hl ((of_decide_eq_true he) ▸ (mem_pairs_iff_selected e I tr φ i j).mp hp)

/-- Direct interface for a Boolean matrix and offset. The list contains
each matching ordered position pair once, and its length is the charged cost. -/
theorem trial_spec (a : Fin k → Fin n → Bool) (η : Fin k → Bool) :
    let φ : Draw k n := (boolMatrix.symm a, boolVec.symm η)
    let f := fun i => B.hash a (table e I tr i)
    let g := fun i => Nat.xor (f i) (B.mask η)
    let hits := B.pairs (2 ^ k) f g
    (∀ i j, (i, j) ∈ hits ↔ tag L (I i).val (I j).val ∈ selected L e U φ) ∧
      B.cost (2 ^ k) f g = ∑ l ∈ selected L e U φ, #(group L U l) ∧
      hits.Nodup ∧ hits.length = B.cost (2 ^ k) f g := by
  intro φ f g hits
  refine ⟨fun i j => ?_, ?_, Pilot.nodup_pairs _ f g, Pilot.length_pairs _ f g⟩
  · simpa only [φ, Equiv.apply_symm_apply] using mem_pairs_iff_selected e I tr φ i j
  · simpa only [φ, Equiv.apply_symm_apply] using cost_eq_selected e I tr φ

end Lookup

section Bounds

theorem ids_length_eq_card (f : Fin u → ℕ) (c : ℕ) :
    (B.ids f c).length = #(univ.filter fun i => f i = c) := by
  refine (List.toFinset_card_of_nodup (Pilot.nodup_ids f c)).symm.trans (congrArg card ?_)
  ext i
  simp

/-- Out-of-range entries are the only positions omitted from the histogram. -/
theorem sum_ids_length_eq_card (C : ℕ) (f : Fin u → ℕ) :
    (∑ c ∈ range C, (B.ids f c).length) = #(univ.filter fun i => f i < C) := by
  simp_rw [ids_length_eq_card]
  simpa only [mem_range] using sum_card_fiberwise_eq_card_filter univ (range C) f

theorem sum_ids_length_le (C : ℕ) (f : Fin u → ℕ) :
    (∑ c ∈ range C, (B.ids f c).length) ≤ u := by
  rw [sum_ids_length_eq_card]
  simpa only [card_univ, Fintype.card_fin] using card_filter_le univ (fun i => f i < C)

theorem sum_ids_length_eq {C : ℕ} (f : Fin u → ℕ) (hf : ∀ i, f i < C) :
    (∑ c ∈ range C, (B.ids f c).length) = u := by
  simp [sum_ids_length_eq_card, hf]

/-- No ordered position pair occurs twice, even with arbitrary repeated keys. -/
theorem cost_le (C : ℕ) (f g : Fin u → ℕ) : B.cost C f g ≤ u * u := by
  change Pilot.cost C f g ≤ u * u
  simpa only [Pilot.length_pairs, Fintype.card_prod, Fintype.card_fin] using
    (Pilot.nodup_pairs C f g).length_le_card

end Bounds

end Pilot.Connecting
