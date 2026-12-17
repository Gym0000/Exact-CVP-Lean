import ExactCVP.ReleaseRadix

/-!
# The representatives of a sorted stream

The state of the comparison is the preceding key, or none before the first
row. Filtering the result at any given key returns exactly the head of the
corresponding input subsequence, including when that subsequence is empty.
-/

namespace CVPRelease.Distinct

variable {u b : ℕ} {f : Fin u → ℕ} {xs ys : List (Fin u)} {p : Option ℕ}

/-- Emit the head of each run, allowing the first run to continue a previous one. -/
def collect (f : Fin u → ℕ) : Option ℕ → List (Fin u) → List (Fin u)
  | _, [] => []
  | prev, i :: is =>
    let rest := collect f (some (f i)) is
    if prev = some (f i) then rest else i :: rest

def representatives (f : Fin u → ℕ) (xs : List (Fin u)) := collect f none xs

/-- The comparison state after reading a prefix. -/
def previous (f : Fin u → ℕ) : Option ℕ → List (Fin u) → Option ℕ
  | prev, [] => prev
  | _, i :: is => previous f (some (f i)) is

theorem previous_snoc (f : Fin u → ℕ) (p : Option ℕ) (xs : List (Fin u)) (i : Fin u) :
    previous f p (xs ++ [i]) = some (f i) := by
  induction xs generalizing p with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem collect_snoc (f : Fin u → ℕ) (p : Option ℕ) (xs : List (Fin u)) (i : Fin u) :
    collect f p (xs ++ [i]) =
      if previous f p xs = some (f i) then collect f p xs else collect f p xs ++ [i] := by
  induction xs generalizing p with
  | nil => by_cases e : p = some (f i) <;> simp [collect, previous, e]
  | cons x xs ih =>
    simp only [List.cons_append, collect, previous, ih]
    split <;> split <;> simp_all

theorem collect_sublist (f : Fin u → ℕ) (p : Option ℕ) (xs : List (Fin u)) :
    (collect f p xs).Sublist xs := by
  induction xs generalizing p with
  | nil => exact .slnil
  | cons i is ih =>
    simp only [collect]
    split
    · exact .cons _ (ih _)
    · exact .cons_cons _ (ih _)

theorem previous_mem {c : ℕ} (h : previous f p xs = some c) :
    p = some c ∨ ∃ i ∈ xs, f i = c := by
  induction xs generalizing p with
  | nil => exact .inl h
  | cons i is ih =>
    rcases ih h with e | ⟨j, hj, ej⟩
    · exact .inr ⟨i, by simp, Option.some.inj e⟩
    · exact .inr ⟨j, List.mem_cons_of_mem _ hj, ej⟩

theorem previous_le {i : Fin u} {c : ℕ}
    (h : (xs ++ [i]).Pairwise (fun a b => f a ≤ f b))
    (e : previous f none xs = some c) : c ≤ f i := by
  obtain ⟨j, hj, rfl⟩ := (previous_mem e).resolve_left (by simp)
  exact (List.pairwise_append.mp h).2.2 j hj i (by simp)

/-- Even when the same ID occurs repeatedly, the entire output subsequence
for a given key is determined by the first matching position. -/
theorem collect_filter (ordered : xs.Pairwise (fun a b => f a ≤ f b))
    (lower : ∀ c, p = some c → ∀ i ∈ xs, c ≤ f i) (c : ℕ) :
    (collect f p xs).filter (fun i => f i == c) =
      if p = some c then [] else (xs.filter fun i => f i == c).head?.toList := by
  induction xs generalizing p with
  | nil => simp [collect]
  | cons i is ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ordered
    have recFilter := ih tail (p := some (f i)) (by
      intro k eq
      cases eq
      exact head)
    by_cases eq : f i = c
    · subst c
      by_cases same : p = some (f i) <;> simp [collect, same, recFilter]
    · have skip : (f i == c) = false := by simp [eq]
      have step : (collect f p (i :: is)).filter (fun j => f j == c) =
          (is.filter fun j => f j == c).head?.toList := by
        simp only [collect]
        split <;> simp [skip, recFilter, eq]
      rw [step]
      by_cases same : p = some c
      · have lt : c < f i := lt_of_le_of_ne (lower c same i (by simp)) (Ne.symm eq)
        have empty : (is.filter fun j => f j == c) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro j hj
          simp [ne_of_gt (lt.trans_le (head j hj))]
        simp [empty, same]
      · simp [skip, same]

theorem collect_strict (ordered : xs.Pairwise (fun a b => f a ≤ f b)) (p : Option ℕ) :
    (collect f p xs).Pairwise (fun a b => f a < f b) := by
  induction xs generalizing p with
  | nil => exact .nil
  | cons i is ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ordered
    simp only [collect]
    split
    · exact ih tail _
    refine .cons ?_ (ih tail _)
    intro j hj
    refine lt_of_le_of_ne (head j ((collect_sublist _ _ _).subset hj)) ?_
    intro eq
    have empty := collect_filter tail (p := some (f i)) (by
      intro k e
      cases e
      exact head) (f i)
    rw [ite_eq_left rfl] at empty
    exact (List.filter_eq_nil_iff.mp empty j hj) (by simp [eq])

/-- A specification relative to the caller's list, before any radix passes. -/
structure FirstIDs (f : Fin u → ℕ) (original result : List (Fin u)) : Prop where
  count : result.length ≤ original.length
  strict : result.Pairwise (fun a b => f a < f b)
  first : ∀ c, result.filter (fun i => f i == c) =
    (original.filter fun i => f i == c).head?.toList

theorem representatives_spec (ordered : xs.Pairwise (fun a b => f a ≤ f b)) :
    FirstIDs f xs (representatives f xs) := by
  refine ⟨(collect_sublist f none xs).length_le, collect_strict ordered none, ?_⟩
  intro c
  exact collect_filter ordered (p := none) (by simp) c

/-- This equality transfers first positions, which permutation alone cannot do. -/
theorem sorted_spec (ordered : (Radix.passes f xs b).Pairwise (fun a b => f a ≤ f b)) :
    FirstIDs f xs (representatives f (Radix.passes f xs b)) := by
  have h := representatives_spec ordered
  refine ⟨h.count.trans_eq (Radix.passes_perm f xs b).length_eq, h.strict, ?_⟩
  intro c
  rw [h.first, Radix.passes_stable]

/-- Any decomposition at the first occurrence determines the unique output
for that key, regardless of later repetitions of the same or different IDs. -/
theorem FirstIDs.first_of_split (h : FirstIDs f xs ys) {i : Fin u}
    {left right : List (Fin u)} (split : xs = left ++ i :: right)
    (earlier : ∀ j ∈ left, f j ≠ f i) :
    ys.filter (fun j => f j == f i) = [i] := by
  have empty : (left.filter fun j => f j == f i) = [] :=
    List.filter_eq_nil_iff.mpr (by intro j hj; simp [earlier j hj])
  rw [h.first, split, List.filter_append, empty]
  simp

/-- Every input key has exactly one representative. The witness includes
its original position as a split with no earlier match. -/
theorem FirstIDs.once (h : FirstIDs f xs ys) {c : ℕ} (hc : c ∈ xs.map f) :
    ∃ i left right, xs = left ++ i :: right ∧ f i = c ∧ (∀ j ∈ left, f j ≠ c) ∧
      ys.filter (fun j => f j == c) = [i] := by
  have split : ∃ i left right, xs = left ++ i :: right ∧ f i = c ∧
      ∀ j ∈ left, f j ≠ c := by
    clear h
    induction xs with
    | nil => simp at hc
    | cons i is ih =>
      by_cases eq : f i = c
      · exact ⟨i, [], is, rfl, eq, by simp⟩
      · obtain ⟨j, left, right, e, hit, prior⟩ := ih (by simpa [eq, Ne.symm eq] using hc)
        refine ⟨j, i :: left, right, by rw [e]; rfl, hit, ?_⟩
        simpa using And.intro eq prior
  obtain ⟨i, left, right, e, rfl, earlier⟩ := split
  exact ⟨i, left, right, e, rfl, earlier, h.first_of_split e earlier⟩

theorem FirstIDs.keys (h : FirstIDs f xs ys) (c : ℕ) : c ∈ ys.map f ↔ c ∈ xs.map f := by
  constructor
  · intro hc
    by_contra miss
    have empty : (xs.filter fun j => f j == c) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro j hj hit
      exact miss (List.mem_map.mpr ⟨j, hj, beq_iff_eq.mp hit⟩)
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp hc
    have mem : j ∈ ys.filter (fun i => f i == c) :=
      List.mem_filter.mpr ⟨hj, beq_iff_eq.mpr eq⟩
    simp [h.first, empty] at mem
  · intro hc
    obtain ⟨i, _, _, _, hit, _, one⟩ := h.once hc
    have mem : i ∈ ys.filter (fun j => f j == c) := by simp [one]
    exact List.mem_map.mpr ⟨i, (List.mem_filter.mp mem).1, hit⟩

theorem FirstIDs.card (h : FirstIDs f xs ys) :
    ys.length = (xs.map f).toFinset.card := by
  have unique : (ys.map f).Nodup := List.pairwise_map.mpr (h.strict.imp (fun lt => ne_of_lt lt))
  have eq : (xs.map f).toFinset = (ys.map f).toFinset := by
    ext c
    simp only [List.mem_toFinset, h.keys]
  rw [eq, List.toFinset_card_of_nodup unique, List.length_map]

end CVPRelease.Distinct
