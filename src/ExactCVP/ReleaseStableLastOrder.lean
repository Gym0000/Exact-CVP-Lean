import ExactCVP.ReleaseDistinct

/-!
# Last representatives in chronological order

The reference selection is a right-to-left pairwise filter on positions.
The physical algorithm instead sorts reversed positions by key, takes the
first of each group and restores order by scanning a membership array.
-/

namespace CVPRelease.StableLast

variable {u : ℕ} {f : Fin u → ℕ} {xs ys : List (Fin u)}

/-- Positions supplied to the stable key sort. -/
def backward (u : ℕ) := (List.finRange u).reverse

@[simp] theorem backward_length (u : ℕ) : (backward u).length = u := by
  simp [backward]

theorem backward_val {k : ℕ} (hk : k < (backward u).length) :
    (backward u)[k].val = u - 1 - k := by
  simp [backward, List.getElem_reverse]

/-- Reference list of positions, independent of the bit budget. -/
def lastIDs (f : Fin u → ℕ) :=
  (List.finRange u).pwFilter (fun i j => f i ≠ f j)

/-- Boolean membership used only to describe a flag, with direct comparison of ID values. -/
def flagged (ys : List (Fin u)) (i : Fin u) : Bool := ys.any fun j => j.val == i.val

@[simp] theorem flagged_iff {i : Fin u} : flagged ys i = true ↔ i ∈ ys := by
  simp [flagged, Fin.val_inj]

/-- The result of a forward scan of the characteristic array of a list. -/
def inOrder (ys : List (Fin u)) :=
  (List.finRange u).filter (flagged ys)

@[simp] theorem mem_inOrder {i : Fin u} : i ∈ inOrder ys ↔ i ∈ ys := by
  simp [inOrder, List.mem_finRange]

theorem inOrder_strict (ys : List (Fin u)) : (inOrder ys).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange u).filter _

theorem inOrder_perm (h : ys.Nodup) : (inOrder ys).Perm ys :=
  (List.perm_ext_iff_of_nodup (inOrder_strict ys).nodup h).mpr fun _ => mem_inOrder

theorem lastIDs_strict (f : Fin u → ℕ) : (lastIDs f).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange u).sublist (List.pwFilter_sublist _)

theorem lastIDs_keys (f : Fin u → ℕ) : ((lastIDs f).map f).Nodup :=
  List.pairwise_map.mpr (List.pairwise_pwFilter _)

/-- A sorted suffix discards an ID precisely when some later ID has its key. -/
theorem mem_pwFilter_iff (f : Fin u → ℕ) (ord : xs.Pairwise (· < ·)) (i : Fin u) :
    i ∈ xs.pwFilter (fun a b => f a ≠ f b) ↔
      i ∈ xs ∧ ∀ j ∈ xs, i < j → f i ≠ f j := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    obtain ⟨lt, tail⟩ := List.pairwise_cons.mp ord
    have test := List.forall_mem_pwFilter (R := fun x y => f x ≠ f y)
      (by
        intro x y z ne
        exact not_and_or.mp (fun h => ne (h.1.trans h.2))) a l
    by_cases eq : i = a
    · subst i
      have miss : a ∉ l := fun ha => (lt a ha).false
      have iff : (∀ j ∈ a :: l, a < j → f a ≠ f j) ↔ (∀ j ∈ l, f a ≠ f j) := by
        constructor
        · exact fun h j hj => h j (List.mem_cons_of_mem _ hj) (lt j hj)
        · intro h j hj hj'
          rcases List.mem_cons.mp hj with rfl | hj
          · exact (lt_irrefl _ hj').elim
          · exact h j hj
      rw [iff]
      by_cases h : ∀ j ∈ l, f a ≠ f j
      · rw [List.pwFilter_cons_of_pos (test.mpr h)]
        exact iff_of_true List.mem_cons_self ⟨List.mem_cons_self, h⟩
      · rw [List.pwFilter_cons_of_neg (mt test.mp h), ih tail]
        simp [h, miss]
    · have reduce : i ∈ List.pwFilter (fun x y => f x ≠ f y) (a :: l) ↔
          i ∈ List.pwFilter (fun x y => f x ≠ f y) l := by
        by_cases h : ∀ j ∈ l, f a ≠ f j
        · rw [List.pwFilter_cons_of_pos (test.mpr h)]
          simp [eq]
        · rw [List.pwFilter_cons_of_neg (mt test.mp h)]
      rw [reduce, ih tail, List.mem_cons, or_iff_right eq]
      apply and_congr_right
      intro hi
      simp [not_lt.mpr (lt i hi).le]

theorem mem_lastIDs (f : Fin u → ℕ) (i : Fin u) :
    i ∈ lastIDs f ↔ ∀ j, i < j → f i ≠ f j := by
  simpa only [lastIDs, List.mem_finRange, true_and, forall_true_left] using
    mem_pwFilter_iff f (List.pairwise_lt_finRange u) i

/-- First in the reverse stream means greatest original ID, even if there
are other, nonconsecutive occurrences of the same key. -/
theorem reverse_first (h : Distinct.FirstIDs f (backward u) ys) (i : Fin u) :
    i ∈ ys ↔ ∀ j, i < j → f i ≠ f j := by
  have all (j : Fin u) : j ∈ backward u := by simp [backward, List.mem_finRange]
  have descending : (backward u).Pairwise (fun a b => b < a) :=
    List.pairwise_reverse.mpr (List.pairwise_lt_finRange u)
  obtain ⟨a, l, r, split, same, earlier, one⟩ :=
    h.once (List.mem_map.mpr ⟨i, all i, rfl⟩)
  have best (j : Fin u) (e : f j = f i) : j ≤ a := by
    have mem := all j
    rw [split, List.mem_append, List.mem_cons] at mem
    rcases mem with left | rfl | right
    · exact (earlier j left e).elim
    · exact le_rfl
    · rw [split] at descending
      exact (List.pairwise_cons.mp (List.pairwise_append.mp descending).2.1).1 j right |>.le
  have iff : i ∈ ys ↔ i = a := by
    have hit : i ∈ ys.filter (fun j => f j == f i) ↔ i ∈ ys := by simp
    rw [← hit, one, List.mem_singleton]
  rw [iff]
  constructor
  · exact fun eq j lt e => (not_lt.mpr ((best j e.symm).trans_eq eq.symm)) lt
  · intro last
    exact le_antisymm (best i rfl) (le_of_not_gt fun lt => last a lt same.symm)

/-- Exact order, with no appeal to equality of the sets of payloads. -/
theorem inOrder_eq (h : Distinct.FirstIDs f (backward u) ys) :
    inOrder ys = lastIDs f := by
  apply (inOrder_strict ys).eq_of_mem_iff (lastIDs_strict f)
  intro i
  rw [mem_inOrder, reverse_first h, mem_lastIDs]

theorem reverse_perm (h : Distinct.FirstIDs f (backward u) ys) :
    (lastIDs f).Perm ys := by
  rw [← inOrder_eq h]
  exact inOrder_perm (h.strict.imp fun lt eq => lt.ne (congrArg f eq))

theorem lastIDs_length (f : Fin u → ℕ) : (lastIDs f).length ≤ u := by
  have sub : (lastIDs f).Sublist (List.finRange u) := List.pwFilter_sublist _
  simpa using sub.length_le

/-- Transfer to any payload relation whose failure is precisely a key
collision. The payload type itself need not have decidable equality. -/
theorem map_pwFilter {α : Type*} (g : Fin u → α) (r : α → α → Prop) [DecidableRel r]
    (eq : ∀ i j, f i ≠ f j ↔ r (g i) (g j)) :
    (lastIDs f).map g = ((List.finRange u).map g).pwFilter r := by
  rw [List.pwFilter_map]
  have rel : (fun i j => f i ≠ f j) = (fun i j => r (g i) (g j)) :=
    funext fun i => funext fun j => propext (eq i j)
  have congruence {p q : Fin u → Fin u → Prop} [dp : DecidableRel p] [dq : DecidableRel q]
      (e : p = q) : (List.finRange u).pwFilter p = (List.finRange u).pwFilter q := by
    subst q
    rw [Subsingleton.elim dp dq]
  exact congrArg (List.map g) (congruence rel)

/-- Specialization for a list addressed by its original IDs. -/
theorem map_get_pwFilter {α : Type*} (l : List α) {key : Fin l.length → ℕ}
    (r : α → α → Prop) [DecidableRel r]
    (eq : ∀ i j, key i ≠ key j ↔ r (l.get i) (l.get j)) :
    (lastIDs key).map l.get = l.pwFilter r := by
  rw [map_pwFilter l.get r eq, List.map_get_finRange]

end CVPRelease.StableLast
