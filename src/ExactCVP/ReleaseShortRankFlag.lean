import ExactCVP.ReleaseShortRankMass

/-!
# Ordered lattice bases and projected suffixes

The basis map can be rectangular. All prefixes use the original column
order, and all projections take place in the ambient Euclidean space.
-/

noncomputable section
namespace CVPRelease.ShortRank

open CVP.FlagBasis CVP.RankGap InnerProductSpace
open CVP.ParityMass.Discrete (rank rank_eq_span)
open scoped InnerProductSpace

variable {m k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : AddSubgroup E) (B : (Fin m → ℝ) →ₗ[ℝ] E)

/-- The coordinate columns of an injective basis map are independent. -/
theorem columns_independent (hB : Function.Injective B) :
    LinearIndependent ℝ (column B) :=
  (Pi.linearIndependent_single_one (Fin m) ℝ).map' B (LinearMap.ker_eq_bot.mpr hB)

/-- The ordinary and Gram–Schmidt flags agree at every cut, including the end. -/
theorem flag_eq_gs (k : ℕ) :
    flag B k = Submodule.span ℝ (gramSchmidt ℝ (column B) '' {i | i.val < k}) := by
  by_cases hk : k < m
  · exact (span_gramSchmidt_Iio ℝ (column B) ⟨k, hk⟩).symm
  · have hall : {i : Fin m | i.val < k} = Set.univ :=
      Set.eq_univ_of_forall fun i => i.isLt.trans_le (le_of_not_gt hk)
    rw [flag, hall, Set.image_univ, Set.image_univ, span_gramSchmidt]

/-- The dimension counts exactly the columns before the cut. -/
theorem finrank_flag (hB : Function.Injective B) (hk : k ≤ m) :
    Module.finrank ℝ (flag B k) = k := by
  have he : column B '' {i | i.val < k} = Set.range (column B ∘ Fin.castLE hk) := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.castLE hk i, i.isLt, rfl⟩
  have hi := (columns_independent B hB).comp (Fin.castLE hk) (Fin.castLE_injective hk)
  rw [flag, he, finrank_span_eq_card hi, Fintype.card_fin]

theorem column_mem_lattice (i : Fin m) : column B i ∈ lattice B := by
  refine ⟨Pi.single i 1, congrArg B ?_⟩
  funext j
  by_cases hj : j = i <;> simp [hj]

/-- At the final cut every integral combination lies in the flag. -/
theorem lattice_subset_flag (hB : Function.Injective B) :
    lattice B ⊆ (flag B m : Set E) := by
  rintro _ ⟨z, rfl⟩
  exact (mem_flag_iff B hB m _).mpr fun i hi => (i.isLt.not_ge hi).elim

theorem span_slice_flag (hL : (L : Set E) = lattice B) (k : ℕ) :
    Submodule.span ℝ (slice L (flag B k) : Set E) = flag B k := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.2) (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, hi, rfl⟩
  exact Submodule.subset_span ⟨hL.symm ▸ column_mem_lattice B i,
    Submodule.subset_span ⟨i, hi, rfl⟩⟩

variable [FiniteDimensional ℝ E]

theorem rank_slice_flag [DiscreteTopology L] (hB : Function.Injective B)
    (hL : (L : Set E) = lattice B) (hk : k ≤ m) : rank (slice L (flag B k)) = k := by
  let _ := slice_discrete L (flag B k)
  rw [rank_eq_span, span_slice_flag L B hL, finrank_flag B hB hk]

/-- No separate rank premise is needed when the basis is given. -/
theorem rank_of_basis [DiscreteTopology L] (hB : Function.Injective B)
    (hL : (L : Set E) = lattice B) : rank L = m := by
  have hsub : L ≤ (flag B m).toAddSubgroup := by
    change (L : Set E) ⊆ (flag B m : Set E)
    rw [hL]
    exact lattice_subset_flag B hB
  have h := rank_slice_flag L B hB hL le_rfl
  rwa [slice, inf_eq_left.mpr hsub] at h

/-- The first projected column at a cut is exactly the unnormalized
Gram–Schmidt vector. This identity does not require independence. -/
theorem project_column_eq_gs (i : Fin m) :
    (flag B i.val)ᗮ.starProjection (column B i) = gramSchmidt ℝ (column B) i := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · have h : Submodule.IsOrtho (flag B i.val) (ℝ ∙ gramSchmidt ℝ (column B) i) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (gramSchmidt_inv_triangular ℝ (column B) (show j < i from hj))
    exact h.symm (Submodule.mem_span_singleton_self _)
  · apply (flag B i.val).le_orthogonal_orthogonal
    rw [gramSchmidt_def, sub_sub_cancel, flag_eq_gs]
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [Submodule.starProjection_singleton]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)

/-- Earlier coordinates may be erased before projecting. Thus the image
used by the Gaussian lemmas really is the projected suffix lattice. -/
theorem projected_eq_suffix (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (k : ℕ) :
    projected L (flag B k) = {y | ∃ z : Fin m → ℤ, (∀ i, i.val < k → z i = 0) ∧
      (flag B k)ᗮ.starProjection (B fun i => (z i : ℝ)) = y} := by
  rw [projected, hL]
  ext y
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    let u (i : Fin m) := if i.val < k then (0 : ℤ) else z i
    refine ⟨u, fun i hi => by simp [u, hi], ?_⟩
    apply sub_eq_zero.mp
    rw [← map_sub, ← map_sub]
    apply Submodule.starProjection_orthogonal_apply_eq_zero
    exact (mem_flag_iff B hB k _).mpr fun i hi => by simp [u, not_lt.mpr hi]
  · rintro ⟨z, _, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, rfl⟩

/-- Infimum of the lengths of the nonzero vectors in the projected suffix. -/
def suffixMinimum (i : Fin m) : ℝ :=
  sInf (norm '' (projected L (flag B i.val) \ {0}))

/-- The factor-two HKZ test compares each suffix minimum with half the
length of its first column after orthogonal projection. -/
def TwoHKZ : Prop :=
  ∀ i : Fin m, ‖(flag B i.val)ᗮ.starProjection (column B i)‖ / 2 ≤ suffixMinimum L B i

theorem suffixMinimum_le (i : Fin m) {y : E}
    (hy : y ∈ projected L (flag B i.val)) (hne : y ≠ 0) :
    suffixMinimum L B i ≤ ‖y‖ :=
  csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg z⟩ ⟨y, ⟨hy, hne⟩, rfl⟩

/-- The minimum test is equivalently a bound on every nonzero image point.
The first column itself witnesses that the set in the infimum is nonempty. -/
theorem twoHKZ_iff (hB : Function.Injective B) (hL : (L : Set E) = lattice B) :
    TwoHKZ L B ↔ ∀ i : Fin m, ∀ y ∈ projected L (flag B i.val), y ≠ 0 →
      ‖gramSchmidt ℝ (column B) i‖ / 2 ≤ ‖y‖ := by
  constructor
  · intro h i y hy hne
    rw [← project_column_eq_gs]
    exact (h i).trans (suffixMinimum_le L B i hy hne)
  · intro h i
    rw [project_column_eq_gs]
    apply le_csInf
    · refine ⟨_, gramSchmidt ℝ (column B) i, ⟨?_, gramSchmidt_ne_zero i
        (columns_independent B hB)⟩, rfl⟩
      exact ⟨column B i, hL.symm ▸ column_mem_lattice B i, project_column_eq_gs B i⟩
    · rintro _ ⟨y, ⟨hy, hne⟩, rfl⟩
      exact h i y hy hne

end CVPRelease.ShortRank
