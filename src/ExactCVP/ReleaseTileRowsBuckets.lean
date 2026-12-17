import ExactCVP.ReleaseTileRowsKeys

/-!
# Matched occurrences by a binary bucket join

Split both lists on the same successive bit positions. An empty side
prunes a branch. Cartesian products occur only inside matching terminal
buckets. The proof counts occurrences even when the source lists repeat.
-/

namespace CVPRelease.TileRows

open Spec Twice CVP.BinaryFiber
open CVP.Recombination (Draw)

section Join

variable {α ι : Type} (f g : α → ι → Bool)

/-- Emit all ordered cross-pairs of equal keys. The offset, if any,
is incorporated in the right key before splitting. -/
def bucketJoin : List ι → List α → List α → List (α × α)
  | [], xs, ys => xs ×ˢ ys
  | i :: is, xs, ys =>
    if xs.isEmpty || ys.isEmpty then []
    else
      bucketJoin is (xs.filter fun a => f a i) (ys.filter fun b => g b i) ++
      bucketJoin is (xs.filter fun a => !(f a i)) (ys.filter fun b => !(g b i))

variable [DecidableEq α]

private theorem leaf_count (xs ys : List α) (a b : α) :
    (xs ×ˢ ys).count (a,b) = xs.count a * ys.count b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.product_cons, List.count_append, ih]
    by_cases e : x = a
    · subst x
      have inj : Function.Injective (fun y : α => (a,y)) :=
        fun _ _ eq => congrArg Prod.snd eq
      rw [List.count_map_of_injective ys _ inj b, List.count_cons_self, Nat.add_mul,
        one_mul, add_comm]
    · have no : (a,b) ∉ ys.map (fun y => (x,y)) := by
        rintro hm
        obtain ⟨_,_,eq⟩ := List.mem_map.mp hm
        exact e (congrArg Prod.fst eq)
      rw [List.count_eq_zero_of_not_mem no, zero_add, List.count_cons_of_ne e]

private theorem filtered_count (p : α → Bool) (xs : List α) (a : α) :
    (xs.filter p).count a = if p a then xs.count a else 0 := by
  split
  · exact List.count_filter ‹_›
  · exact List.count_eq_zero_of_not_mem fun hm => ‹¬p a = true› (List.mem_filter.mp hm).2

open scoped Classical in
/-- Every matching pair of occurrences reaches one leaf, including
diagonal pairs, reversed pairs and hash collisions. -/
theorem bucketJoin_count (is : List ι) (xs ys : List α) (a b : α) :
    (bucketJoin f g is xs ys).count (a,b) =
      if ∀ i ∈ is, f a i = g b i then xs.count a * ys.count b else 0 := by
  induction is generalizing xs ys with
  | nil => simp only [bucketJoin, leaf_count, List.not_mem_nil, false_implies, implies_true,
      ite_true]
  | cons i is ih =>
    rw [bucketJoin]
    split
    · rename_i empty
      rw [Bool.or_eq_true, List.isEmpty_iff, List.isEmpty_iff] at empty
      rcases empty with rfl | rfl <;> simp
    · rw [List.count_append, ih, ih]
      simp only [filtered_count, List.forall_mem_cons]
      cases f a i <;> cases g b i <;> simp

omit [DecidableEq α] in
theorem mem_bucketJoin {is : List ι} {xs ys : List α} {a b : α} :
    (a,b) ∈ bucketJoin f g is xs ys ↔
      a ∈ xs ∧ b ∈ ys ∧ ∀ i ∈ is, f a i = g b i := by
  classical
  rw [← List.count_pos_iff, bucketJoin_count]
  split
  · rename_i eq
    rw [and_iff_left eq]
    by_cases ha : a ∈ xs
    · rw [Nat.mul_pos_iff_of_pos_left (List.count_pos_iff.mpr ha), List.count_pos_iff,
        and_iff_right ha]
    · simp [ha, List.count_eq_zero_of_not_mem ha]
  · rename_i ne
    simp [ne]

omit [DecidableEq α] in
theorem bucketJoin_nodup (is : List ι) {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup) :
    (bucketJoin f g is xs ys).Nodup := by
  classical
  apply List.nodup_iff_count_le_one.mpr
  rintro ⟨a,b⟩
  rw [bucketJoin_count, hx.count, hy.count]
  split_ifs <;> decide

end Join

variable {n k : ℕ}

/-- A row of the binary matrix applied to the original integer coefficients.
Taking the remainder is deferred until after summation. -/
def hashDot (φ : Draw k n) (a : Coeff n) (i : Fin k) : ℤ :=
  (List.ofFn fun j => Int.ofNat (φ.1 i j).val * a j).foldr (· + ·) 0

/-- Both keys use the same polarity for the binary split. -/
def leftBit (φ : Draw k n) (a : Coeff n) (i : Fin k) : Bool :=
  decide (hashDot φ a i % 2 = 0)

def rightBit (φ : Draw k n) (b : Coeff n) (i : Fin k) : Bool :=
  decide ((hashDot φ b i + Int.ofNat (φ.2 i).val) % 2 = 0)

/-- Allow the caller to express the input in a different coordinate
system. In the original basis the conversion is the identity. -/
def hashPairsWith (code : Coeff n → Coeff n) (φ : Draw k n) (xs : List (Coeff n)) :
    List (Pair n) :=
  bucketJoin (fun a => leftBit φ (code a)) (fun b => rightBit φ (code b))
    (List.finRange k) xs xs

/-- The hash pass in the original integer coordinates. -/
def hashPairs (φ : Draw k n) (xs : List (Coeff n)) : List (Pair n) :=
  hashPairsWith id φ xs

theorem hashDot_cast (φ : Draw k n) (a : Coeff n) (i : Fin k) :
    (hashDot φ a i : Bit) = φ.1.mulVec (fun j => (a j : Bit)) i := by
  simp only [hashDot, ← List.sum_eq_foldr, List.sum_ofFn, Int.cast_sum, Int.cast_mul,
    Int.ofNat_eq_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, Matrix.mulVec, dotProduct]

private theorem bit_eq_iff (x y : ℤ) :
    decide (x % 2 = 0) = decide (y % 2 = 0) ↔ (x : Bit) = (y : Bit) := by
  rw [ZMod.intCast_eq_intCast_iff', Nat.cast_ofNat, decide_eq_decide]
  omega

theorem hash_eq_iff (φ : Draw k n) (a b : Coeff n) :
    (∀ i ∈ List.finRange k, leftBit φ a i = rightBit φ b i) ↔
      φ.1.mulVec (fun j => (a j : Bit)) = φ.1.mulVec (fun j => (b j : Bit)) + φ.2 := by
  simp only [List.mem_finRange, true_implies, leftBit, rightBit, bit_eq_iff,
    Int.cast_add, Int.ofNat_eq_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
    hashDot_cast, funext_iff, Pi.add_apply]

theorem mem_hashPairsWith (code : Coeff n → Coeff n) (φ : Draw k n)
    (xs : List (Coeff n)) (a b : Coeff n) :
    (a,b) ∈ hashPairsWith code φ xs ↔
      a ∈ xs ∧ b ∈ xs ∧ φ.1.mulVec (fun j => (code a j : Bit)) =
        φ.1.mulVec (fun j => (code b j : Bit)) + φ.2 := by
  rw [hashPairsWith, mem_bucketJoin, hash_eq_iff]

theorem hashPairsWith_nodup (code : Coeff n → Coeff n) (φ : Draw k n)
    {xs : List (Coeff n)} (nd : xs.Nodup) : (hashPairsWith code φ xs).Nodup :=
  bucketJoin_nodup _ _ _ nd nd

/-- Multiplicity in the actual output, without any distinctness assumption. -/
theorem hashPairs_count (φ : Draw k n) (xs : List (Coeff n)) (a b : Coeff n) :
    (hashPairs φ xs).count (a,b) =
      if φ.1.mulVec (fun j => (a j : Bit)) = φ.1.mulVec (fun j => (b j : Bit)) + φ.2
      then xs.count a * xs.count b else 0 := by
  rw [hashPairs, hashPairsWith, bucketJoin_count]
  simp only [id_eq, hash_eq_iff]

#print axioms bucketJoin
#print axioms leaf_count
#print axioms filtered_count
#print axioms bucketJoin_count
#print axioms mem_bucketJoin
#print axioms bucketJoin_nodup
#print axioms hashDot
#print axioms leftBit
#print axioms rightBit
#print axioms hashPairsWith
#print axioms hashPairs
#print axioms hashDot_cast
#print axioms bit_eq_iff
#print axioms hash_eq_iff
#print axioms mem_hashPairsWith
#print axioms hashPairsWith_nodup
#print axioms hashPairs_count

end CVPRelease.TileRows
