import ExactCVP.ReleaseWeightsTickets

/-!
# Finite counting probabilities and normalization error

The sample space is averaged with counting measure. A decoded event is a
preimage, so no structure or injectivity is required of the payload type.
-/

namespace CVPRelease.Weights

open Finset

variable {N : ℕ} {α : Type*} {β : Type*}

/-- Uniform expectation on a finite sample space. -/
noncomputable def mean [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

/-- Indicator of an arbitrary payload event. -/
noncomputable def hit (s : Set β) : β → ℝ := s.indicator (fun _ => 1)

theorem hit_mem (s : Set β) (y : β) : hit s y ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : y ∈ s
  · simp [hit, h]
  · simp [hit, h]

/-- Event probability for a function of a uniform finite input. -/
noncomputable def prob [Fintype α] (X : α → β) (s : Set β) : ℝ :=
  mean fun x => hit s (X x)

theorem prob_eq_card [Fintype α] (X : α → β) (s : Set β) [DecidablePred (fun x => X x ∈ s)] :
    prob X s = (#{x | X x ∈ s} : ℝ) / Fintype.card α := by
  unfold prob mean
  rw [← sum_boole]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases h : X x ∈ s <;> simp [h, hit]

theorem mean_const [Fintype α] [Nonempty α] (c : ℝ) : mean (fun _ : α => c) = c := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp [mean, nsmul_eq_mul, mul_div_cancel_left₀ _ hc]

/-- Expectation for weights divided by their sum. -/
noncomputable def weighted (w f : Fin N → ℝ) : ℝ :=
  (∑ i, w i * f i) / ∑ i, w i

/-- Categorical law on decoded values. Each index contributes separately. -/
noncomputable def law (w : Fin N → ℝ) (decode : Fin N → β) (s : Set β) : ℝ :=
  weighted w fun i => hit s (decode i)

theorem law_eq_sum (w : Fin N → ℝ) (decode : Fin N → β) (s : Set β)
    [DecidablePred (fun i => decode i ∈ s)] :
    law w decode s = (∑ i with decode i ∈ s, w i) / ∑ i, w i := by
  unfold law weighted
  rw [sum_filter]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : decode i ∈ s <;> simp [hit, h]

theorem weighted_mem {w f : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (hpos : 0 < ∑ i, w i)
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) : weighted w f ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (sum_nonneg fun i _ => mul_nonneg (hw i) (hf i).1) hpos.le,
    (div_le_one hpos).mpr ?_⟩
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) (hf i).2

theorem law_mem {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (hpos : 0 < ∑ i, w i)
    (decode : Fin N → β) (s : Set β) : law w decode s ∈ Set.Icc (0 : ℝ) 1 :=
  weighted_mem hw hpos fun _ => hit_mem _ _

theorem total_cast (A : Fin N → ℕ) : (total A : ℝ) = ∑ i, (A i : ℝ) := by
  rw [total_eq_sum, Nat.cast_sum]

theorem mean_ticket (A : Fin N → ℕ) (f : Fin N → ℝ) :
    mean (fun t => f (ticket A t)) = weighted (fun i => A i) f := by
  rw [mean, sum_ticket, Fintype.card_fin, total_cast, weighted]

/-- The exact categorical law on a uniform ticket. -/
theorem ticket_law (A : Fin N → ℕ) (decode : Fin N → β) (s : Set β) :
    prob (fun t => decode (ticket A t)) s = law (fun i => A i) decode s :=
  mean_ticket A (fun i => hit s (decode i))

theorem ticket_singleton (A : Fin N → ℕ) (i : Fin N) :
    prob (ticket A) {i} = (A i : ℝ) / total A := by
  rw [prob_eq_card, Fintype.card_fin]
  simp [ticket_fiber_card]

theorem sum_error {u w : Fin N → ℝ} {ε : ℝ} (hu : ∀ i, |u i - w i| ≤ ε) :
    |(∑ i, u i) - ∑ i, w i| ≤ N * ε := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum (s := univ)
    fun i _ => hu i).trans_eq (by simp)

/-- Center the test at the approximate mean. The normalization term then
cancels and each pointwise error is multiplied by a number of magnitude ≤ 1. -/
theorem weighted_error {u w f : Fin N → ℝ} {ε : ℝ}
    (hu : ∀ i, 0 ≤ u i) (hpos : 0 < ∑ i, u i) (hmass : 1 ≤ ∑ i, w i)
    (hclose : ∀ i, |u i - w i| ≤ ε) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    |weighted u f - weighted w f| ≤ N * ε := by
  have hwpos : 0 < ∑ i, w i := lt_of_lt_of_le zero_lt_one hmass
  have hmean := weighted_mem hu hpos hf
  have hcenter :
      (weighted u f - weighted w f) * (∑ i, w i) =
        ∑ i, (u i - w i) * (f i - weighted u f) := by
    have h1 : weighted u f * (∑ i, u i) = ∑ i, u i * f i :=
      div_mul_cancel₀ _ hpos.ne'
    have h2 : weighted w f * (∑ i, w i) = ∑ i, w i * f i :=
      div_mul_cancel₀ _ hwpos.ne'
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul]
    rw [h2, ← h1]
    ring
  calc
    _ ≤ |weighted u f - weighted w f| * (∑ i, w i) :=
      le_mul_of_one_le_right (abs_nonneg _) hmass
    _ = |∑ i, (u i - w i) * (f i - weighted u f)| := by
      rw [← hcenter, abs_mul, abs_of_pos hwpos]
    _ ≤ ∑ i, |(u i - w i) * (f i - weighted u f)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, ε := by
      apply sum_le_sum
      intro i _
      have hd : |f i - weighted u f| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [(hf i).1, (hf i).2, hmean.1, hmean.2]
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans (hclose i)
    _ = _ := by simp

variable {A : Fin N → ℕ} {w : Fin N → ℝ} {b : ℕ} {ε : ℝ}

/-- The scaled integer mass is still at least one half. -/
theorem scaled_mass_lower (hmass : 1 ≤ ∑ i, w i)
    (hclose : ∀ i, |(A i : ℝ) / 2 ^ b - w i| ≤ ε) (hsmall : N * ε ≤ 1 / 2) :
    1 / 2 ≤ (total A : ℝ) / 2 ^ b := by
  rw [total_cast, sum_div]
  have h := (abs_le.mp (sum_error (u := fun i => (A i : ℝ) / 2 ^ b) hclose)).1
  linarith

theorem total_pos (hmass : 1 ≤ ∑ i, w i)
    (hclose : ∀ i, |(A i : ℝ) / 2 ^ b - w i| ≤ ε) (hsmall : N * ε ≤ 1 / 2) :
    0 < total A := by
  have h := scaled_mass_lower hmass hclose hsmall
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, zero_div] at h
  norm_num at h

theorem weighted_scale (A : Fin N → ℕ) (b : ℕ) (f : Fin N → ℝ) :
    weighted (fun i => (A i : ℝ) / 2 ^ b) f = weighted (fun i => A i) f := by
  unfold weighted
  simp only [div_mul_eq_mul_div, ← sum_div]
  exact div_div_div_cancel_right₀ (by positivity) _ _

/-- Uniform approximation of all tests with values in the unit interval. -/
theorem normalized_test_error (hmass : 1 ≤ ∑ i, w i)
    (hclose : ∀ i, |(A i : ℝ) / 2 ^ b - w i| ≤ ε) (hsmall : N * ε ≤ 1 / 2)
    {f : Fin N → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    |weighted (fun i => A i) f - weighted w f| ≤ N * ε := by
  rw [← weighted_scale A b]
  have h := scaled_mass_lower hmass hclose hsmall
  rw [total_cast, sum_div] at h
  exact weighted_error (fun i => by positivity) (lt_of_lt_of_le (by norm_num) h)
    hmass hclose hf

/-- Positivity and a simultaneous all-event bound with constant one. -/
theorem normalization (hmass : 1 ≤ ∑ i, w i)
    (hclose : ∀ i, |(A i : ℝ) / 2 ^ b - w i| ≤ ε) (hsmall : N * ε ≤ 1 / 2)
    (decode : Fin N → β) :
    0 < total A ∧ ∀ s : Set β, |law (fun i => A i) decode s - law w decode s| ≤ N * ε :=
  ⟨total_pos hmass hclose hsmall, fun s =>
    normalized_test_error hmass hclose hsmall (fun i => hit_mem s (decode i))⟩

end CVPRelease.Weights
