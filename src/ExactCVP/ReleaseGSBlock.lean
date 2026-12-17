import ExactCVP.ReleaseGSGeometry

/-!
# A one-position shift in a Gram–Schmidt block

A new leading column displaces the first `d - 1` old columns by one place.
Only the error modulo the preceding new columns matters for the comparison.
-/

namespace CVPRelease.GS

open InnerProductSpace Module

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The preceding position in the same block, with no modular wraparound. -/
def prev (j : Fin d) (hj : 0 < j.val) : Fin d :=
  ⟨j.val - 1, Nat.lt_trans (Nat.sub_lt hj (Nat.zero_lt_succ 0)) j.isLt⟩

@[simp] theorem prev_val (j : Fin d) (hj : 0 < j.val) : (prev j hj).val = j.val - 1 :=
  rfl

/-- The old column at position `j - 1` agrees with a positive integral
multiple of the new column at `j`, modulo the new prefix and `S`. -/
def Shifted (S : Submodule ℝ E) (f g : Fin d → E) : Prop :=
  ∀ (j : Fin d) (hj : 0 < j.val), ∃ a : ℤ, 1 ≤ a ∧
    (a : ℝ) • g j - f (prev j hj) ∈ prefixSpan S g j.val

variable {S T : Submodule ℝ E} {f g : Fin d → E}

theorem Shifted.enlarge (h : Shifted S f g) (hst : S ≤ T) : Shifted T f g := by
  intro j hj
  obtain ⟨a, ha, hm⟩ := h j hj
  exact ⟨a, ha, (show prefixSpan S g j.val ≤ prefixSpan T g j.val from
    sup_le_sup_right hst _) hm⟩

/-- One step recovers an old column in the new prefix through `j`. -/
theorem Shifted.old_mem (h : Shifted S f g) (j : Fin d) (hj : 0 < j.val) :
    f (prev j hj) ∈ prefixSpan S g (j.val + 1) := by
  obtain ⟨a, _, hm⟩ := h j hj
  have hn := mem_prefixSpan S g (i := j) (Nat.lt_succ_self j.val)
  exact (Submodule.sub_mem_iff_right _ (Submodule.smul_mem _ (a : ℝ) hn)).mp
    (prefixSpan_mono S g (Nat.le_succ _) hm)

/-- The first `k` old columns lie in the first `k + 1` new columns over `S`.
The bound on `k` is essential since the last old column has no successor. -/
theorem Shifted.prefix_le (h : Shifted S f g) (k : ℕ) (hk : k < d) :
    prefixSpan S f k ≤ prefixSpan S g (k + 1) := by
  induction k with
  | zero =>
    rw [prefixSpan_zero]
    exact le_prefixSpan _ _ _
  | succ k ih =>
    have hprev := (ih (by omega)).trans (prefixSpan_mono S g (Nat.le_succ _))
    refine prefixSpan_le _ _ (le_prefixSpan _ _ _) fun i hi => ?_
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hil | hie
    · exact hprev (mem_prefixSpan S f hil)
    · have he : i = prev ⟨k + 1, hk⟩ (Nat.succ_pos k) := Fin.ext hie
      rw [he]
      exact h.old_mem ⟨k + 1, hk⟩ (Nat.succ_pos k)

/-- The precise subspace inclusion needed at the two compared positions. -/
theorem Shifted.before_le (h : Shifted S f g) (j : Fin d) (hj : 0 < j.val) :
    prefixSpan S f (prev j hj).val ≤ prefixSpan S g j.val := by
  have hincl := h.prefix_le _ (prev j hj).isLt
  rwa [show (prev j hj).val + 1 = j.val by rw [prev_val]; omega] at hincl

/-- Once the first new column belongs to the old block, every subsequent
one does too. This direction uses the nonzero coefficient in each step. -/
theorem Shifted.end_le [NeZero d] (h : Shifted S f g) (hfirst : g 0 ∈ prefixSpan S f d) :
    prefixSpan S g d ≤ prefixSpan S f d := by
  suffices ∀ k, k ≤ d → prefixSpan S g k ≤ prefixSpan S f d from this d le_rfl
  intro k hk
  induction k with
  | zero => rw [prefixSpan_zero]; exact le_prefixSpan _ _ _
  | succ k ih =>
    have hprev := ih (by omega)
    refine prefixSpan_le _ _ (le_prefixSpan _ _ _) fun i hi => ?_
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hil | hie
    · exact hprev (mem_prefixSpan S g hil)
    by_cases hi0 : i.val = 0
    · rwa [show i = 0 from Fin.ext hi0]
    obtain ⟨a, ha, hm⟩ := h i (Nat.pos_of_ne_zero hi0)
    rw [← hie] at hprev
    have ha' : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hold := mem_prefixSpan S f (prev i (Nat.pos_of_ne_zero hi0)).isLt
    exact (Submodule.smul_mem_iff _ ha').mp
      ((Submodule.sub_mem_iff_left _ hold).mp (hprev hm))

variable [FiniteDimensional ℝ E]

/-- Full rank here means that the new block adds `d` dimensions to `S`.
For abstract columns one must also place the first new column in the old
block. This membership is automatic for changes of coordinates. -/
theorem Shifted.end_eq_of_fullRank [NeZero d] (h : Shifted S f g)
    (hfirst : g 0 ∈ prefixSpan S f d)
    (hrank : finrank ℝ (prefixSpan S g d) = finrank ℝ S + d) :
    prefixSpan S g d = prefixSpan S f d := by
  apply Submodule.eq_of_le_of_finrank_le (h.end_le hfirst)
  rw [hrank, prefixSpan_end]
  refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
  simpa only [Fintype.card_fin, Set.finrank] using finrank_range_le_card (R := ℝ) f

/-- Scaled comparison for any witness at this position. -/
theorem Shifted.scaled_le (h : Shifted S f g) (j : Fin d) (hj : 0 < j.val) {a : ℝ}
    (hm : a • g j - f (prev j hj) ∈ prefixSpan S g j.val) :
    |a| * ‖gs S g j‖ ≤ ‖gs S f (prev j hj)‖ :=
  scaled_norm_le (h.before_le j hj) hm

/-- Each noninitial residual is at most its predecessor in the old order. -/
theorem Shifted.gs_le (h : Shifted S f g) (j : Fin d) (hj : 0 < j.val) :
    ‖gs S g j‖ ≤ ‖gs S f (prev j hj)‖ := by
  obtain ⟨a, ha, hm⟩ := h j hj
  have hone : (1 : ℝ) ≤ |(a : ℝ)| := le_trans (by exact_mod_cast ha) (le_abs_self _)
  exact (le_mul_of_one_le_left (norm_nonneg _) hone).trans (h.scaled_le j hj hm)

/-- It suffices to bound the first column after projecting away `S`. -/
theorem Shifted.gs_bound [NeZero d] (h : Shifted S f g) {R : ℝ}
    (hfirst : ‖gs S g 0‖ ≤ R) (hold : ∀ i, ‖gs S f i‖ ≤ R) (j : Fin d) :
    ‖gs S g j‖ ≤ R := by
  rcases Nat.eq_zero_or_pos j.val with hj | hj
  · rwa [show j = 0 from Fin.ext hj]
  · exact (h.gs_le j hj).trans (hold _)

theorem Shifted.gs_bound_of_norm [NeZero d] (h : Shifted S f g) {R : ℝ}
    (hfirst : ‖g 0‖ ≤ R) (hold : ∀ i, ‖gs S f i‖ ≤ R) (j : Fin d) :
    ‖gs S g j‖ ≤ R :=
  h.gs_bound ((norm_gs_le _ _ _).trans hfirst) hold j

/-- Comparison in Mathlib's Gram–Schmidt notation, without a fixed prefix. -/
theorem Shifted.gramSchmidt_le (h : Shifted ⊥ f g) (j : Fin d) (hj : 0 < j.val) :
    ‖gramSchmidt ℝ g j‖ ≤ ‖gramSchmidt ℝ f (prev j hj)‖ := by
  simpa only [gs_bot] using h.gs_le j hj

theorem Shifted.gramSchmidt_bound [NeZero d] (h : Shifted ⊥ f g) {R : ℝ}
    (hfirst : ‖g 0‖ ≤ R) (hold : ∀ i, ‖gramSchmidt ℝ f i‖ ≤ R) (j : Fin d) :
    ‖gramSchmidt ℝ g j‖ ≤ R := by
  simpa only [gs_bot] using h.gs_bound_of_norm hfirst (by simpa only [gs_bot]) j

end CVPRelease.GS
