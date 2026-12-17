import ExactCVP.ReleasePickSuccessor

/-!
# Reusing the squared-length array after projection

Project the columns starting at t onto the orthogonal complement of the first
t columns. At every subsequent column, Gram–Schmidt on this projected suffix
produces exactly the original vector. Thus the next choice can read a slice
of the same rational input.
-/

namespace CVPRelease.Pick

open CVP.FlagBasis ShortRank InnerProductSpace

variable {m t : ℕ}

private theorem offset_lt {a : ℕ} (ha : a < m - t) : t + a < m := by
  induction t generalizing m with
  | zero => rw [Nat.zero_add]; exact ha
  | succ t ih =>
    cases m with
    | zero => exact (Nat.not_lt_zero a (by rw [Nat.zero_sub] at ha; exact ha)).elim
    | succ m =>
      rw [Nat.succ_add]
      exact Nat.succ_lt_succ (ih (by rw [Nat.succ_sub_succ] at ha; exact ha))

/-- Original column index of a suffix entry. -/
def offset (t : ℕ) (j : Fin (m - t)) : Fin m := ⟨t + j.val, offset_lt j.isLt⟩

/-- Drop the first t entries. The array needs no recomputation. -/
def suffixData (xs : Fin m → ℚ) (t : ℕ) (j : Fin (m - t)) : ℚ := xs (offset t j)

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (B : (Fin m → ℝ) →ₗ[ℝ] E)

/-- Ordered suffix, with each column projected away from the discarded flag. -/
def suffix (t : ℕ) : (Fin (m - t) → ℝ) →ₗ[ℝ] E :=
  ∑ j : Fin (m - t), (LinearMap.proj j).smulRight
    ((flag B t)ᗮ.starProjection (column B (offset t j)))

theorem column_suffix (t : ℕ) (j : Fin (m - t)) :
    column (suffix B t) j = (flag B t)ᗮ.starProjection (column B (offset t j)) := by
  rw [column, suffix, LinearMap.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro a _ ha
    rw [LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.single_eq_of_ne ha, zero_smul]
  · simp

/-- The first column after projection is the GS vector at the original cut. -/
theorem first_column_suffix (ht : t < m) :
    column (suffix B t) ⟨0, Nat.sub_pos_of_lt ht⟩ =
      gramSchmidt ℝ (column B) ⟨t, ht⟩ := by
  rw [column_suffix]
  exact project_column_eq_gs B ⟨t, ht⟩

private theorem suffix_flag_le (t : ℕ) (j : Fin (m - t)) :
    flag (suffix B t) j.val ≤ flag B (offset t j).val := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, ha, rfl⟩
  rw [column_suffix, Submodule.starProjection_orthogonal_val]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨offset t a, Nat.add_lt_add_left ha t, rfl⟩)
    (flag_mono B (Nat.le_add_right t j.val) ((flag B t).starProjection_apply_mem _))

private theorem project_mem_suffix_flag (t : ℕ) (j : Fin (m - t)) {x : E}
    (hx : x ∈ flag B (offset t j).val) :
    (flag B t)ᗮ.starProjection x ∈ flag (suffix B t) j.val := by
  suffices h : flag B (offset t j).val ≤
      (flag (suffix B t) j.val).comap (flag B t)ᗮ.starProjection.toLinearMap from h hx
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, ha, rfl⟩
  change (flag B t)ᗮ.starProjection (column B a) ∈ flag (suffix B t) j.val
  rcases lt_or_ge a.val t with h | h
  · have hm : column B a ∈ flag B t := Submodule.subset_span ⟨a, h, rfl⟩
    rw [Submodule.starProjection_orthogonal_apply_eq_zero hm]
    exact Submodule.zero_mem _
  · change a.val < t + j.val at ha
    let b : Fin (m - t) := ⟨a.val - t, by omega⟩
    have he : offset t b = a := Fin.ext (Nat.add_sub_of_le h)
    refine Submodule.subset_span ⟨b, show a.val - t < j.val by omega, ?_⟩
    rw [column_suffix, he]

/-- Orthogonal projection of the suffix does not change any of the GS
vectors at or after the cut. There is no independence hypothesis. -/
theorem gramSchmidt_suffix (t : ℕ) (j : Fin (m - t)) :
    gramSchmidt ℝ (column (suffix B t)) j = gramSchmidt ℝ (column B) (offset t j) := by
  rw [← project_column_eq_gs, ← project_column_eq_gs, column_suffix]
  let K := flag B (offset t j).val
  let x := column B (offset t j)
  have hK : flag B t ≤ K := flag_mono B (Nat.le_add_right t j.val)
  have hv : Kᗮ.starProjection x ∈ Kᗮ := Kᗮ.starProjection_apply_mem x
  have hfix : (flag B t)ᗮ.starProjection (Kᗮ.starProjection x) = Kᗮ.starProjection x :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.orthogonal_le hK hv)
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact Submodule.orthogonal_le (suffix_flag_le B t j) hv
  · apply (flag (suffix B t) j.val).le_orthogonal_orthogonal
    change (flag B t)ᗮ.starProjection x - Kᗮ.starProjection x ∈ _
    rw [← hfix, ← map_sub, Submodule.starProjection_orthogonal_val (K := K), sub_sub_cancel]
    exact project_mem_suffix_flag B t j (K.starProjection_apply_mem x)

theorem suffixData_exact (xs : Fin m → ℚ) (hx : ∀ a, (xs a : ℝ) = gsSquared B a)
    (t : ℕ) (j : Fin (m - t)) :
    (suffixData xs t j : ℝ) = gsSquared (suffix B t) j := by
  rw [suffixData, hx, gsSquared, gsSquared, gramSchmidt_suffix]

/-- When the old prefix still passes at a new radius, the rank of the
full cut is the old prefix length plus the cut in the projected suffix. -/
theorem k_eq_add_suffix {R : ℝ} (hR : 0 ≤ R) (ht : t ≤ k B R) :
    k B R = t + k (suffix B t) R := by
  have pass := ((le_gsPrefix_iff B hR (k := k B R)).mp le_rfl).2
  have pass' := ((le_gsPrefix_iff (suffix B t) hR (k := k (suffix B t) R)).mp le_rfl).2
  have hm := k_le B R
  have hm' := k_le (suffix B t) R
  apply le_antisymm
  · have h : k B R - t ≤ k (suffix B t) R := by
      refine (le_gsPrefix_iff _ hR).mpr ⟨Nat.sub_le_sub_right hm t, fun a ha => ?_⟩
      rw [gramSchmidt_suffix]
      exact pass _ (offset_lt ha)
    omega
  · refine (le_gsPrefix_iff _ hR).mpr ⟨by omega, fun a ha => ?_⟩
    rcases lt_or_ge a.val t with h | h
    · exact pass a (h.trans_le ht)
    · let b : Fin (m - t) := ⟨a.val - t, by omega⟩
      have he : offset t b = a := Fin.ext (Nat.add_sub_of_le h)
      have hb := pass' b (show a.val - t < k (suffix B t) R by omega)
      rwa [gramSchmidt_suffix, he] at hb

end

end CVPRelease.Pick
