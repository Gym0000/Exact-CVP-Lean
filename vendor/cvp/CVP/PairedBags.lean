module

public import CVP.RoutedOrder
public import CVP.MiddleMoments

/-!
# From chronological arrivals to the two independence estimates

The list of surviving edges of a node is a permutation of the list
formed group by group from the children's *ordered* output streams. The
permutation is used only for computing the two moments of that node.
-/

@[expose] public section
namespace CVP.PairStream
open CVP.PairMoments
open CVP.Poisson (leafLists)

variable {m : ℕ} {α β κ : Type*}

private theorem atKey_append' [DecidableEq κ] (k : κ) (xs ys : List (κ × α)) :
    atKey k (xs ++ ys) = atKey k xs ++ atKey k ys := List.filterMap_append

private theorem key_count [DecidableEq κ] [DecidableEq α] (k : κ) (a : α) (xs : List (κ × α)) :
    (atKey k xs).count a = xs.count (k,a) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨i,x⟩ := p
    by_cases h : i = k
    · subst i
      by_cases hx : x = a <;> simp [atKey, hx] at ih ⊢ <;> exact ih
    · simpa [atKey, List.count_cons, h] using ih

theorem perm_by_key [DecidableEq κ] {xs ys : List (κ × α)}
    (h : ∀ k, (atKey k xs).Perm (atKey k ys)) : xs.Perm ys := by
  classical
  rw [List.perm_iff_count]
  rintro ⟨k,x⟩
  rw [← key_count, ← key_count]
  exact (h k).count_eq _

variable [DecidableEq κ] (R : Rules α κ)

/-- The side streams at a root bucket are restrictions by the value
key of the corresponding child streams. -/
theorem split_direct (j : Fin m) (k : κ) (xs : List (Record m α)) :
    split (atKey (j,k) (xs.map (direct R))) =
      ⟨bucket (R.key 0) k (leafLists xs (j,false)),
       bucket (R.key 0) k (leafLists xs (j,true))⟩ := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨⟨i,d⟩,ds,x⟩ := p
    cases d <;> by_cases ij : i = j <;> by_cases xk : R.key 0 x = k <;>
      simp [leafLists, Poisson.split, split, atKey, direct, onSide, bucket, ij, xk,
        List.filterMap_cons, Sum.getLeft?, Sum.getRight?] at ih ⊢ <;> simp_all

def taggedEdges (i : Fin m) (xs ys : List α) : List (Edge m α κ) :=
  (matching (R.key 0) xs ys).map fun e => ((i, R.key 0 e.1), e)

private theorem atKey_row (i j : Fin m) (k : κ) (x : α) (ys : List α) :
    atKey (j,k) ((((ys.map (Prod.mk x)).filter
      fun e => decide (R.key 0 e.1 = R.key 0 e.2))).map
        fun e => ((i, R.key 0 e.1), e)) =
      if i = j ∧ R.key 0 x = k then (bucket (R.key 0) k ys).map (Prod.mk x) else [] := by
  induction ys with
  | nil => simp [bucket, atKey]
  | cons y ys ih =>
    by_cases h : R.key 0 x = R.key 0 y <;> by_cases hi : i = j <;>
      by_cases hx : R.key 0 x = k <;> by_cases hy : R.key 0 y = k <;>
      simp [List.filter_cons, atKey, bucket, h, hi, hx, hy] at ih ⊢ <;> grind

theorem tagged_atKey (i j : Fin m) (k : κ) (xs ys : List α) :
    atKey (j,k) (taggedEdges R i xs ys) =
      if i = j then (bucket (R.key 0) k xs).product (bucket (R.key 0) k ys) else [] := by
  induction xs with
  | nil => simp [taggedEdges, matching, List.product, bucket, atKey]
  | cons x xs ih =>
    let row := ((ys.map (Prod.mk x)).filter fun e =>
      decide (R.key 0 e.1 = R.key 0 e.2)).map (fun e => ((i, R.key 0 e.1), e))
    have e : taggedEdges R i (x :: xs) ys = row ++ taggedEdges R i xs ys := by
      simp only [taggedEdges, matching, List.product, List.flatMap_cons,
        List.filter_append, List.map_append, row]
    rw [e, atKey_append', ih, show atKey (j,k) row = _ from atKey_row R i j k x ys]
    by_cases h : i = j <;> by_cases hk : R.key 0 x = k <;>
      simp [h, hk, bucket, List.product]

abbrev Sides (m : ℕ) (α : Type*) := Digit m → List α

def trimSide (full : Bool) (xs : List α) : List α :=
  if full then xs else firsts (R.key 0) xs

def byGroup (full : Bool) (s : Sides m α) (i : Fin m) :=
  taggedEdges R i (trimSide R full (s (i,false))) (trimSide R full (s (i,true)))

def trial (full : Bool) (xs ys : List α) :=
  (matching (R.key 0) (trimSide R full xs) (trimSide R full ys)).map
    (fun e => R.combine 0 e.1 e.2)

def collect (full : Bool) (js : List (Fin m)) (s : Sides m α) :=
  js.flatMap fun j => trial R full (s (j,false)) (s (j,true))

theorem byGroup_atKey (full : Bool) (s : Sides m α) (i : Fin m) (k : κ) :
    atKey (i,k) ((List.finRange m).flatMap (byGroup R full s)) =
      (bucket (R.key 0) k (trimSide R full (s (i,false)))).product
        (bucket (R.key 0) k (trimSide R full (s (i,true)))) := by
  suffices aux : ∀ js : List (Fin m), js.Nodup →
      atKey (i,k) (js.flatMap (byGroup R full s)) =
        if i ∈ js then atKey (i,k) (byGroup R full s i) else [] by
    rw [aux _ (List.nodup_finRange m), ite_eq_left (List.mem_finRange _), byGroup,
      tagged_atKey, ite_eq_left rfl]
  intro js hd
  induction js with
  | nil => simp [atKey]
  | cons a js ih =>
    rw [List.nodup_cons] at hd
    rw [List.flatMap_cons, atKey_append', ih hd.2]
    by_cases h : a = i
    · subst a
      simp [hd.1]
    · have ne := Ne.symm h
      rw [byGroup, tagged_atKey, ite_eq_right h, List.nil_append]
      simp [ne]

theorem map_byGroup (full : Bool) (s : Sides m α) (js : List (Fin m)) :
    (js.flatMap (byGroup R full s)).map (emit R) = collect R full js s := by
  simp only [collect, byGroup, trial, taggedEdges, List.map_flatMap, List.map_map,
    Function.comp_def, emit]

theorem subOut_bag (xs : List (Record m α)) (k : ℕ) :
    (subOut R k xs).Perm (collect R false (List.finRange m) (leafLists (layers R k xs))) := by
  rw [← map_byGroup, subOut, midAtRoot]
  apply List.Perm.map (emit R)
  apply perm_by_key
  rintro ⟨i,b⟩
  rw [middle_by_key, split_direct, byGroup_atKey]
  simp only [trimSide, Bool.false_eq_true, ↓reduceIte, bucket_firsts, firstPair]
  exact List.Perm.refl _

theorem outputs_bag (xs : List (Record m α)) (k : ℕ) (depth : ∀ p ∈ xs, p.inner.length = k) :
    (outputs R xs).Perm (collect R true (List.finRange m) (leafLists (layers R k xs))) := by
  rw [outputs, ← map_byGroup, online_eq_layers R k xs depth]
  apply List.Perm.map
  apply perm_by_key
  rintro ⟨i,b⟩
  rw [byGroup_atKey]
  have h := root_by_key (i,b) ((layers R k xs).map (direct R))
  rw [split_direct] at h
  exact h

end CVP.PairStream
