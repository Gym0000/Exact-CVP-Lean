import ExactCVP.ReleasePickExact

/-!
# Finite search and disjoint rank intervals

The score table contains one entry for each of the positive indices up to the
limit. The fold compares stored scores and keeps the earlier index on a tie.
The interval estimate is independent of how ranks or scores are computed.
-/

namespace CVPRelease.Pick

/-- One score evaluation per candidate, in increasing order. -/
def scores (f : ℕ → ℕ) (limit : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 limit).map fun i => (i, f i)

theorem scores_length (f : ℕ → ℕ) (limit : ℕ) :
    (scores f limit).length = limit := by simp [scores]

theorem scores_indices (f : ℕ → ℕ) (limit : ℕ) :
    (scores f limit).map Prod.fst = List.range' 1 limit := by
  simp [scores, Function.comp_def]

theorem mem_scores_iff (f : ℕ → ℕ) (limit : ℕ) (p : ℕ × ℕ) :
    p ∈ scores f limit ↔ 1 ≤ p.1 ∧ p.1 ≤ limit ∧ p.2 = f p.1 := by
  rw [scores, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hi
    exact ⟨by dsimp; omega, by dsimp; omega, rfl⟩
  · rintro ⟨hp, hlim, he⟩
    exact ⟨p.1, List.mem_range'.mpr ⟨p.1 - 1, by omega, by omega⟩, Prod.ext rfl he.symm⟩

private def keepBest (p q : ℕ × ℕ) : ℕ × ℕ := if q.2 < p.2 then q else p

private theorem fold_best (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    let b := ps.foldl keepBest p
    b ∈ p :: ps ∧ ∀ q ∈ p :: ps, b.2 ≤ q.2 := by
  induction ps generalizing p with
  | nil => simp
  | cons q ps ih =>
    rw [List.foldl_cons]
    obtain ⟨hb, hmin⟩ := ih (keepBest p q)
    have hpq : keepBest p q = p ∨ keepBest p q = q := by
      unfold keepBest
      split <;> simp
    have hle := hmin _ List.mem_cons_self
    refine ⟨?_, fun a ha => ?_⟩
    · rcases List.mem_cons.mp hb with he | hm
      · rw [he]
        simp only [List.mem_cons]
        tauto
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hle.trans (by unfold keepBest; split <;> omega)
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hle.trans (by unfold keepBest; split <;> omega)
      exact hmin _ (List.mem_cons_of_mem _ ha)

/-- Return a minimizing index in [1, limit]. The sentinel zero is used
only for an empty search. -/
def search (f : ℕ → ℕ) (limit : ℕ) : ℕ :=
  match scores f limit with
  | [] => 0
  | p :: ps => (ps.foldl keepBest p).1

theorem search_spec (f : ℕ → ℕ) {limit : ℕ} (h : 0 < limit) :
    let i := search f limit
    1 ≤ i ∧ i ≤ limit ∧ ∀ j, 1 ≤ j → j ≤ limit → f i ≤ f j := by
  unfold search
  cases he : scores f limit with
  | nil =>
    have hl := scores_length f limit
    rw [he, List.length_nil] at hl
    omega
  | cons p ps =>
    obtain ⟨hb, hmin⟩ := fold_best p ps
    rw [← he] at hb hmin
    obtain ⟨h₁, h₂, heq⟩ := (mem_scores_iff ..).mp hb
    refine ⟨h₁, h₂, fun j hj hj' => ?_⟩
    exact heq.symm.trans_le (hmin (j, f j) ((mem_scores_iff ..).mpr ⟨hj, hj', rfl⟩))

section Intervals

variable {α : Type*} [Preorder α] {D : Set α} {k : α → ℕ} {lo hi : ℕ → α}
    {limit n : ℕ}

/-- A telescoping estimate for disjoint intervals (lo i, hi i]. It includes
the initial rank in the budget. Monotonicity is needed only on D. -/
theorem disjoint_sum_le (hk : MonotoneOn k D)
    (hlo : ∀ i, 1 ≤ i → lo i ∈ D) (hhi : ∀ i, 1 ≤ i → hi i ∈ D)
    (hord : ∀ i, 1 ≤ i → lo i ≤ hi i) (hsep : ∀ i, 1 ≤ i → hi i ≤ lo (i + 1))
    (t : ℕ) :
    k (lo 1) + ∑ j ∈ Finset.range t, (k (hi (j + 1)) - k (lo (j + 1))) ≤
      k (lo (t + 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : 1 ≤ t + 1 := Nat.succ_pos _
    have h₁ := hk (hlo _ ht) (hhi _ ht) (hord _ ht)
    have h₂ := hk (hhi _ ht) (hlo _ (Nat.succ_pos _)) (hsep _ ht)
    rw [Finset.sum_range_succ, ← Nat.add_assoc]
    exact (Nat.add_le_add_right ih _).trans
      ((Nat.add_sub_of_le h₁).trans_le h₂)

/-- Every minimizer obeys the integer average bound. The stronger numerator
subtracts the rank already present before the first interval. -/
theorem min_gap_le (hk : MonotoneOn k D) (hbound : ∀ x ∈ D, k x ≤ n)
    (hlo : ∀ i, 1 ≤ i → lo i ∈ D) (hhi : ∀ i, 1 ≤ i → hi i ∈ D)
    (hord : ∀ i, 1 ≤ i → lo i ≤ hi i) (hsep : ∀ i, 1 ≤ i → hi i ≤ lo (i + 1))
    (hlim : 0 < limit) {gap : ℕ}
    (hmin : ∀ i, 1 ≤ i → i ≤ limit → gap ≤ k (hi i) - k (lo i)) :
    gap ≤ (n - k (lo 1)) / limit := by
  have hsum := (disjoint_sum_le hk hlo hhi hord hsep limit).trans
    (hbound _ (hlo _ (Nat.succ_pos _)))
  have hle : gap * limit ≤
      ∑ j ∈ Finset.range limit, (k (hi (j + 1)) - k (lo (j + 1))) := by
    calc
      gap * limit = ∑ _j ∈ Finset.range limit, gap := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun j hj =>
        hmin (j + 1) (Nat.succ_pos _) (Finset.mem_range.mp hj)
  exact (Nat.le_div_iff_mul_le hlim).mpr (by omega)

end Intervals

end CVPRelease.Pick
