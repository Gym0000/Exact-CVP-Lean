import ExactCVP.ReleaseSlotsSpec

/-! Recover the exact positions and stable slices of every key from the
ordered permutation. These facts also determine the local register update. -/

open LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose

namespace CVPRelease.Slots

variable {u c k a p : ℕ} {f : Fin u → ℕ} {ys xs : List (Fin u)} {i : Fin u}

/-- A complete traversal of the original IDs in nondecreasing key order. -/
structure Ordered (f : Fin u → ℕ) (ys : List (Fin u)) : Prop where
  perm : ys.Perm (List.finRange u)
  sorted : ys.Pairwise (fun i j => f i ≤ f j)

theorem Ordered.length (h : Ordered f ys) : ys.length = u :=
  h.perm.length_eq.trans List.length_finRange

theorem Ordered.mem (h : Ordered f ys) (i : Fin u) : i ∈ ys :=
  h.perm.mem_iff.mpr (by simp)

theorem Ordered.nodup (h : Ordered f ys) : ys.Nodup :=
  h.perm.nodup_iff.mpr (List.nodup_finRange u)

theorem Ordered.radix {b : ℕ} (bound : ∀ i, f i < 2^b) (perm : xs.Perm (List.finRange u)) :
    Ordered f (Radix.passes f xs b) :=
  ⟨(Radix.passes_perm f xs b).trans perm, Radix.passes_sorted bound xs⟩

/-- An offset is below the cut exactly when its key is below the threshold. -/
theorem Ordered.cut (h : Ordered f ys) (hk : k < ys.length) (c : ℕ) :
    k < below f c ↔ f ys[k] < c := by
  let test := fun i => decide (f i < c)
  rw [below_perm h.perm]
  change k < (ys.filter test).length ↔ _
  have split (n : ℕ) : ys.filter test =
      (ys.take n).filter test ++ (ys.drop n).filter test := by
    rw [← List.filter_append, List.take_append_drop]
  constructor
  · intro lt
    by_contra! ge
    have after : (ys.drop k).filter test = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.getElem_drop]
      simp only [test, decide_eq_true_eq]
      have len : k+j < ys.length := by simp only [List.length_drop] at hj; omega
      by_cases zero : j = 0
      · subst j
        exact not_lt.mpr ge
      · exact not_lt.mpr (ge.trans (List.pairwise_iff_getElem.mp h.sorted k (k+j) hk len
          (by omega)))
    rw [split k, after, List.append_nil] at lt
    have le := List.length_filter_le test (ys.take k)
    simp only [List.length_take] at le
    omega
  · intro lt
    have before : (ys.take (k+1)).filter test = ys.take (k+1) := by
      apply List.filter_eq_self.mpr
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [List.length_take] at hj
      rw [List.getElem_take]
      simp only [test, decide_eq_true_eq]
      by_cases eq : j = k
      · subst j
        exact lt
      · exact (List.pairwise_iff_getElem.mp h.sorted j k (by omega) hk (by omega)).trans_lt lt
    rw [split (k+1), before, List.length_append, List.length_take]
    omega

theorem Ordered.interval (h : Ordered f ys) (hk : k < ys.length) (c : ℕ) :
    k ∈ rg (below f c) (multiplicity f c) ↔ f ys[k] = c := by
  rw [mem_rg, ← below_succ]
  have := h.cut hk c
  have := h.cut hk (c+1)
  omega

theorem Ordered.contains (h : Ordered f ys) (hk : k < ys.length) :
    k ∈ rg (home f ys[k]) (multiplicity f (f ys[k])) :=
  (h.interval hk _).mpr rfl

theorem Ordered.first (h : Ordered f ys) (i : Fin u) :
    ∃ hk : home f i < ys.length, f ys[home f i] = f i ∧
      ∀ j (hj : j < ys.length), j < home f i → f ys[j] < f i := by
  have hk := (home_lt f i).trans_eq h.length.symm
  refine ⟨hk, (h.interval hk _).mp ?_, fun j hj => (h.cut hj (f i)).mp⟩
  have := multiplicity_pos f i
  rw [mem_rg, home]
  omega

theorem Ordered.prefix_eq (h : Ordered f ys) (c : ℕ) :
    ys.take (below f c) = ys.filter (fun i => decide (f i < c)) := by
  let test := fun i => decide (f i < c)
  have before : (ys.take (below f c)).filter test = ys.take (below f c) := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_take] at hj
    rw [List.getElem_take]
    exact decide_eq_true ((h.cut (by omega : j < ys.length) c).mp (by omega))
  have after : (ys.drop (below f c)).filter test = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_drop]
    simp only [test, decide_eq_true_eq, ← h.cut _ c]
    omega
  have split := congrArg (List.filter test) (List.take_append_drop (below f c) ys)
  rwa [List.filter_append, before, after, List.append_nil] at split

/-- The entire slice, in traversal order. This includes absent keys. -/
theorem Ordered.slice (h : Ordered f ys) (c : ℕ) :
    (ys.drop (below f c)).take (multiplicity f c) = ys.filter (fun i => f i == c) := by
  let eq := fun i => f i == c
  have left : (ys.take (below f c)).filter eq = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    rw [h.prefix_eq] at hx
    exact fun he => (of_decide_eq_true (List.mem_filter.mp hx).2).ne (beq_iff_eq.mp he)
  have right : (ys.drop (below f (c+1))).filter eq = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_drop]
    have len : below f (c+1)+j < ys.length := by simp only [List.length_drop] at hj; omega
    have cut := h.cut len (c+1)
    simp only [eq, beq_iff_eq]
    omega
  have mid : ((ys.drop (below f c)).take (multiplicity f c)).filter eq =
      (ys.drop (below f c)).take (multiplicity f c) := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_take, List.length_drop] at hj
    rw [List.getElem_take, List.getElem_drop]
    apply beq_iff_eq.mpr
    exact (h.interval (by omega : below f c+j < ys.length) c).mp (by rw [mem_rg]; omega)
  have split : ys.take (below f c) ++ ((ys.drop (below f c)).take (multiplicity f c) ++
      ys.drop (below f (c+1))) = ys := by
    rw [below_succ, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have filtered := congrArg (List.filter eq) split
  rwa [List.filter_append, List.filter_append, left, mid, right, List.append_nil,
    List.nil_append] at filtered

/-- At entry both registers are zero. Later they describe exactly the preceding ID. -/
inductive Previous (f : Fin u → ℕ) (ys : List (Fin u)) : ℕ → ℕ → ℕ → Prop
  | initial : Previous f ys 0 0 0
  | row {k : ℕ} (hk : k < ys.length) : Previous f ys (k+1) (f ys[k]) (home f ys[k])

theorem Previous.advance (prev : Previous f ys k p a) (h : Ordered f ys) (hk : k < ys.length) :
    p ≤ f ys[k] ∧ a ≤ k ∧ home f ys[k] = if p = f ys[k] then a else k := by
  have here := (mem_rg.mp (h.contains hk)).1
  cases prev with
  | initial => exact ⟨Nat.zero_le _, le_rfl, by simp; omega⟩
  | @row l hl =>
    have le := List.pairwise_iff_getElem.mp h.sorted l (l+1) hl hk (by omega)
    have last := (mem_rg.mp (h.contains hl)).1
    refine ⟨le, by omega, ?_⟩
    split
    · next eq => exact (home_eq_iff _ _ _).mpr eq.symm
    · next ne =>
      have lt : l < home f ys[l+1] := (h.cut hl _).mpr (lt_of_le_of_ne le ne)
      omega

end CVPRelease.Slots
