import ExactCVP.ReleaseTileRowsBuckets
import ExactCVP.ReadbackCVP
import ExactCVP.HashPack

/-!
# Stable bucket products in big-endian order

A test is true on the lower half of a bucket range. The list of tests may
repeat indices or omit them. All filtering below is on lists of occurrences.
-/

namespace CVPRelease.BucketOrder

open Pilot
open TileRows (bucketJoin)

private theorem pack_snoc (bs : List Bool) (b : Bool) :
    B.pack (bs ++ [b]) = 2 * B.pack bs + b.toNat := by
  rw [B.pack, List.foldl_append]
  rfl

/-- Prepending a digit shifts just that digit by the entire suffix width. -/
theorem pack_cons (b : Bool) (bs : List Bool) :
    B.pack (b :: bs) = b.toNat * 2 ^ bs.length + B.pack bs := by
  induction bs using List.reverseRecOn with
  | nil => simp [B.pack]
  | append_singleton bs d ih =>
    rw [← List.cons_append, pack_snoc, pack_snoc, ih, List.length_append,
      List.length_singleton, pow_succ]
    ring

section Stable

variable {α ι : Type} (f g : α → ι → Bool)

/-- Pack a true-first sequence of tests as a big-endian integer. -/
def key (is : List ι) (x : α) : ℕ :=
  B.pack (is.map fun i => !(f x i))

/-- The stable subsequence of rows in bucket `c`. -/
def bucket (is : List ι) (xs : List α) (c : ℕ) : List α :=
  xs.filter fun x => key f is x == c

theorem key_lt (is : List ι) (x : α) : key f is x < 2 ^ is.length := by
  simpa only [key, List.length_map] using R.Input.pack_length (is.map fun i => !(f x i))

theorem key_cons (i : ι) (is : List ι) (x : α) :
    key f (i :: is) x = (if f x i then 0 else 2 ^ is.length) + key f is x := by
  rw [key, List.map_cons, pack_cons, List.length_map]
  cases f x i <;> simp [key]

/-- The low and high halves of the scan agree with stable filtering by
the leading test and then scanning the remaining tests from zero. -/
theorem bucket_cons (i : ι) (is : List ι) (xs : List α) (b : Bool)
    {c : ℕ} (hc : c < 2 ^ is.length) :
    bucket f (i :: is) xs ((if b then 0 else 2 ^ is.length) + c) =
      bucket f is (xs.filter fun x => if b then f x i else !(f x i)) c := by
  rw [bucket, bucket, List.filter_filter]
  apply List.filter_congr
  intro x _
  have hx := key_lt f is x
  rw [key_cons]
  cases b <;> cases f x i <;> simp <;> omega

/-- Scanning all bucket IDs in increasing order gives exactly the recursive
join, with the same left-major order within each leaf. -/
theorem scan_eq_bucketJoin (is : List ι) (xs ys : List α) :
    ((List.range (2 ^ is.length)).flatMap fun c =>
      (bucket f is xs c).product (bucket g is ys c)) = bucketJoin f g is xs ys := by
  induction is generalizing xs ys with
  | nil =>
    simp [bucketJoin, bucket, key, B.pack]
    rfl
  | cons i is ih =>
    rw [bucketJoin]
    split
    · rename_i empty
      rw [Bool.or_eq_true, List.isEmpty_iff, List.isEmpty_iff] at empty
      rcases empty with rfl | rfl <;> simp [bucket, List.product]
    · rw [List.length_cons, pow_succ, mul_two, List.range_add, List.flatMap_append,
        List.flatMap_map, ← ih, ← ih]
      apply congrArg₂ (· ++ ·)
      · apply List.flatMap_congr
        intro c hc
        have lt := List.mem_range.mp hc
        simpa only [↓reduceIte, zero_add] using
          congrArg₂ List.product (bucket_cons f i is xs true lt) (bucket_cons g i is ys true lt)
      · apply List.flatMap_congr
        intro c hc
        have lt := List.mem_range.mp hc
        exact congrArg₂ List.product (bucket_cons f i is xs false lt) (bucket_cons g i is ys false lt)

private theorem map_product {β : Type} (v : β → α) (xs ys : List β) :
    (xs.product ys).map (fun p => (v p.1, v p.2)) = (xs.map v).product (ys.map v) := by
  simp only [List.product, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]

/-- Any enumeration of rows may be used as payload, including a many-to-one
map. The pilot enumerates positions before the payload map is applied. -/
theorem map_pairs_eq_bucketJoin {u : ℕ} (is : List ι) (v : Fin u → α) :
    (B.pairs (2 ^ is.length) (fun i => key f is (v i)) (fun i => key g is (v i))).map
      (fun p => (v p.1, v p.2)) = bucketJoin f g is (List.ofFn v) (List.ofFn v) := by
  rw [← scan_eq_bucketJoin, B.pairs, List.map_flatMap, List.ofFn_eq_map]
  apply List.flatMap_congr
  intro c _
  rw [map_product, bucket, bucket, List.filter_map, List.filter_map]
  rfl

end Stable

#print axioms pack_snoc
#print axioms pack_cons
#print axioms key
#print axioms bucket
#print axioms key_lt
#print axioms key_cons
#print axioms bucket_cons
#print axioms scan_eq_bucketJoin
#print axioms map_product
#print axioms map_pairs_eq_bucketJoin

end CVPRelease.BucketOrder
