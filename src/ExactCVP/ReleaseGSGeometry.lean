import CVP.FlagBasis
import Mathlib

/-!
# Orthogonal residuals of a block of columns

The subspace `S` records the columns already processed before the block.
The prefix length counts columns of the block only.
-/

noncomputable section

namespace CVPRelease.GS

open InnerProductSpace
open scoped InnerProductSpace

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The fixed subspace together with the first `k` columns. -/
def prefixSpan (S : Submodule ℝ E) (f : Fin d → E) (k : ℕ) : Submodule ℝ E :=
  S ⊔ Submodule.span ℝ (f '' {i | i.val < k})

variable (S : Submodule ℝ E) (f : Fin d → E)

@[simp] theorem prefixSpan_zero : prefixSpan S f 0 = S := by
  simp [prefixSpan]

theorem prefixSpan_end : prefixSpan S f d = S ⊔ Submodule.span ℝ (Set.range f) := by
  have h : {i : Fin d | i.val < d} = Set.univ := Set.eq_univ_of_forall Fin.isLt
  rw [prefixSpan, h, Set.image_univ]

theorem le_prefixSpan (k : ℕ) : S ≤ prefixSpan S f k :=
  le_sup_left

theorem prefixSpan_mono {k l : ℕ} (h : k ≤ l) : prefixSpan S f k ≤ prefixSpan S f l :=
  sup_le_sup_left (Submodule.span_mono (Set.image_mono fun _ hi => lt_of_lt_of_le hi h)) S

theorem mem_prefixSpan {i : Fin d} {k : ℕ} (hi : i.val < k) : f i ∈ prefixSpan S f k :=
  (show Submodule.span ℝ (f '' {i | i.val < k}) ≤ prefixSpan S f k from le_sup_right)
    (Submodule.subset_span ⟨i, hi, rfl⟩)

theorem prefixSpan_le {k : ℕ} {T : Submodule ℝ E} (hs : S ≤ T)
    (hf : ∀ i : Fin d, i.val < k → f i ∈ T) : prefixSpan S f k ≤ T := by
  refine sup_le hs (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, hi, rfl⟩
  exact hf i hi

theorem prefixSpan_bot (j : Fin d) :
    prefixSpan ⊥ f j.val = Submodule.span ℝ (f '' Set.Iio j) := by
  rw [prefixSpan, bot_sup_eq]
  rfl

section Projection

variable [FiniteDimensional ℝ E]

/-- Gram–Schmidt residual of column `j` after a fixed subspace `S`. -/
def gs (j : Fin d) : E := (prefixSpan S f j.val)ᗮ.starProjection (f j)

theorem norm_gs_eq_infDist (j : Fin d) :
    ‖gs S f j‖ = Metric.infDist (f j) (prefixSpan S f j.val) := by
  rw [gs, Submodule.starProjection_orthogonal_val,
    ← Submodule.dist_starProjection_eq_infDist, dist_eq_norm]

theorem norm_gs_le (j : Fin d) : ‖gs S f j‖ ≤ ‖f j‖ :=
  Submodule.norm_starProjection_apply_le _ _

/-- The projection formula agrees with Mathlib's recursive Gram–Schmidt,
including when an earlier column or the current residual vanishes. -/
@[simp] theorem gs_bot (j : Fin d) : gs ⊥ f j = gramSchmidt ℝ f j := by
  simp only [gs, prefixSpan_bot]
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · rw [Submodule.mem_orthogonal']
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      exact gramSchmidt_inv_triangular ℝ f hi
    | zero => exact inner_zero_right _
    | add _ _ _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul _ _ _ hx => rw [real_inner_smul_right, hx, mul_zero]
  · apply Submodule.le_orthogonal_orthogonal
    rw [← span_gramSchmidt_Iio ℝ f j, gramSchmidt_def' ℝ f j, add_sub_cancel_left]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [Submodule.starProjection_singleton]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_Iio.mp hi, rfl⟩)

/-- Projecting the relation to the smaller orthogonal complement removes
the error term. The old residual then projects onto the scaled new one. -/
theorem project_scaled {U V : Submodule ℝ E} {x y : E} {a : ℝ}
    (hUV : U ≤ V) (hxy : a • y - x ∈ V) :
    a • Vᗮ.starProjection y = Vᗮ.starProjection (Uᗮ.starProjection x) := by
  have hz := Submodule.starProjection_orthogonal_apply_eq_zero hxy
  rw [map_sub, map_smul, sub_eq_zero] at hz
  rw [hz]
  exact congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_starProjection_of_le
      (Submodule.orthogonal_le hUV) x).symm

/-- The distance estimate retains the full scale factor. -/
theorem scaled_norm_le {U V : Submodule ℝ E} {x y : E} {a : ℝ}
    (hUV : U ≤ V) (hxy : a • y - x ∈ V) :
    |a| * ‖Vᗮ.starProjection y‖ ≤ ‖Uᗮ.starProjection x‖ := by
  rw [← Real.norm_eq_abs, ← norm_smul, project_scaled hUV hxy]
  exact Submodule.norm_starProjection_apply_le _ _

end Projection

section Append

variable {n : ℕ} (t : Fin n → E)

/-- Appending columns leaves the original prefixes intact. -/
theorem prefixSpan_append_left {k : ℕ} (hk : k ≤ d) :
    prefixSpan S (Fin.append f t) k = prefixSpan S f k := by
  apply le_antisymm
  · refine prefixSpan_le _ _ (le_prefixSpan _ _ _) ?_
    intro i
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact fun hi => mem_prefixSpan S f (i := i) hi
    | right i =>
      intro hi
      change d + i.val < k at hi
      omega
  · refine prefixSpan_le _ _ (le_prefixSpan _ _ _) fun i hi => ?_
    simpa only [Fin.append_left] using
      (mem_prefixSpan S (Fin.append f t) (i := Fin.castAdd n i) (k := k) hi)

/-- The subspace seen by the suffix is exactly the completed block. -/
theorem prefixSpan_append_right (k : ℕ) :
    prefixSpan S (Fin.append f t) (d + k) = prefixSpan (prefixSpan S f d) t k := by
  apply le_antisymm
  · refine prefixSpan_le _ _ ((le_prefixSpan S f d).trans (le_prefixSpan _ _ _)) ?_
    intro i
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact fun _ => le_prefixSpan _ _ _ (mem_prefixSpan S f i.isLt)
    | right i =>
      rw [Fin.append_right]
      exact fun hi => mem_prefixSpan _ t (Nat.lt_of_add_lt_add_left hi)
  · refine prefixSpan_le _ _ ?_ fun i hi => ?_
    · rw [← prefixSpan_append_left S f t le_rfl]
      exact prefixSpan_mono _ _ (Nat.le_add_right _ _)
    · simpa only [Fin.append_right] using
        (mem_prefixSpan S (Fin.append f t) (i := Fin.natAdd d i) (k := d + k)
          (Nat.add_lt_add_left hi d))

variable [FiniteDimensional ℝ E]

theorem gs_append_left (i : Fin d) :
    gs S (Fin.append f t) (Fin.castAdd n i) = gs S f i := by
  simp only [gs, Fin.val_castAdd, prefixSpan_append_left S f t i.isLt.le, Fin.append_left]

theorem gs_append_right (i : Fin n) :
    gs S (Fin.append f t) (Fin.natAdd d i) = gs (prefixSpan S f d) t i := by
  simp only [gs, Fin.val_natAdd, prefixSpan_append_right, Fin.append_right]

/-- A fixed prefix may be supplied as an actual list of preceding columns. -/
theorem gramSchmidt_append_right (i : Fin n) :
    gramSchmidt ℝ (Fin.append f t) (Fin.natAdd d i) =
      gs (Submodule.span ℝ (Set.range f)) t i := by
  rw [← gs_bot, gs_append_right, prefixSpan_end, bot_sup_eq]

end Append

end CVPRelease.GS
