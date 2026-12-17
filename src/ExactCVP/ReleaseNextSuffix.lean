import ExactCVP.ReleasePick
import ExactCVP.ReleaseFlagWindow

/-!
# Reusing the actual projected suffix

Dropping the first coordinates commutes with evaluating the basis and
projecting. The same identity over integer inputs identifies the lattice,
and projecting off any further prefix recovers the corresponding original
suffix minimum. Thus the next call inherits the geometric input conditions.
-/

namespace CVPRelease.Next

open CVP.FlagBasis CVP.RankGap Pick ShortRank

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m t j : ℕ}
    (L : AddSubgroup E) (B : (Fin m → ℝ) →ₗ[ℝ] E)

private theorem offset_injective (t : ℕ) : Function.Injective (offset (m := m) t) := by
  intro a b h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : t + a.val = t + b.val))

/-- On real coordinates, projection discards exactly the prefix. -/
theorem suffix_apply (t : ℕ) (x : Fin m → ℝ) :
    suffix B t (x ∘ offset t) = (flag B t)ᗮ.starProjection (B x) := by
  suffices h : (suffix B t).comp (LinearMap.funLeft ℝ ℝ (offset t)) =
      (flag B t)ᗮ.starProjection.toLinearMap.comp B from DFunLike.congr_fun h x
  apply (Pi.basisFun ℝ (Fin m)).ext
  intro a
  rw [Pi.basisFun_apply]
  change suffix B t ((Pi.single a (1 : ℝ)) ∘ offset t) =
    (flag B t)ᗮ.starProjection (column B a)
  rcases lt_or_ge a.val t with ha | ha
  · have he : (Pi.single a (1 : ℝ)) ∘ offset t = 0 := by
      funext b
      exact Pi.single_eq_of_ne (show offset t b ≠ a from fun h =>
        ha.not_ge (h ▸ (show t ≤ (offset t b).val from Nat.le_add_right _ _))) _
    have hc : column B a ∈ flag B t := Submodule.subset_span ⟨a, ha, rfl⟩
    rw [he, map_zero, Submodule.starProjection_orthogonal_apply_eq_zero hc]
  · let b : Fin (m - t) := ⟨a.val - t, by omega⟩
    have hab : offset t b = a := Fin.ext (Nat.add_sub_of_le ha)
    have he : (Pi.single a (1 : ℝ)) ∘ offset t = Pi.single b 1 := by
      funext c
      simp only [Function.comp_apply, ← hab, Pi.single_apply, (offset_injective t).eq_iff]
    rw [he, ← hab]
    exact column_suffix B t b

/-- The projected suffix is still a basis of its real span, even at a full cut. -/
theorem suffix_injective (hB : Function.Injective B) (t : ℕ) :
    Function.Injective (suffix B t) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨x, rfl⟩ := (offset_injective t).surjective_comp_right y
  rw [suffix_apply, projection_eq_zero_iff, mem_flag_iff B hB] at hy
  exact funext fun b => hy (offset t b) (Nat.le_add_right _ _)

/-- The orthogonal image consists of all integral combinations of the
projected trailing columns, with no choice of representatives in the result. -/
theorem lattice_suffix (hL : (L : Set E) = lattice B) (t : ℕ) :
    (projectedGroup L (flag B t) : Set E) = lattice (suffix B t) := by
  rw [coe_projectedGroup, projected, hL]
  ext y
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z ∘ offset t, suffix_apply B t (fun i => (z i : ℝ))⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨z, rfl⟩ := (offset_injective t).surjective_comp_right u
    exact ⟨_, ⟨z, rfl⟩, (suffix_apply B t (fun i => (z i : ℝ))).symm⟩

/-- Inside the original flag at the cumulative cut, the new prefix is
the orthogonal complement of the discarded prefix. -/
theorem flag_suffix (hB : Function.Injective B) (htj : t + j ≤ m) :
    flag (suffix B t) j = flag B (t + j) ⊓ (flag B t)ᗮ := by
  have hle := flag_mono B (Nat.le_add_right t j)
  apply Submodule.eq_of_le_of_finrank_eq
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, hb, rfl⟩
    rw [column_suffix]
    refine ⟨?_, (flag B t)ᗮ.starProjection_apply_mem _⟩
    rw [Submodule.starProjection_orthogonal_val]
    exact Submodule.sub_mem _ (Submodule.subset_span
      ⟨offset t b, Nat.add_lt_add_left hb t, rfl⟩) (hle ((flag B t).starProjection_apply_mem _))
  · rw [finrank_flag _ (suffix_injective B hB t) (by omega : j ≤ m - t),
      FlagWindow.finrank_flag_window B hB (Nat.le_add_right t j) htj, Nat.add_sub_cancel_left]

/-- Projecting an image point off the next flag is the single projection
off the cumulative flag, pointwise for every real lift. -/
theorem project_suffix (hB : Function.Injective B) (htj : t + j ≤ m) (x : E) :
    (flag (suffix B t) j)ᗮ.starProjection ((flag B t)ᗮ.starProjection x) =
      (flag B (t + j))ᗮ.starProjection x := by
  let S := flag B t
  let U := flag B (t + j)
  let y := Sᗮ.starProjection x
  have hle : S ≤ U := flag_mono B (Nat.le_add_right t j)
  have hz : Uᗮ.starProjection y ∈ Uᗮ := Uᗮ.starProjection_apply_mem y
  rw [flag_suffix B hB htj]
  refine Eq.trans ?_ (FlagWindow.project_nested hle x)
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact Submodule.orthogonal_le inf_le_left hz
  · apply Submodule.le_orthogonal_orthogonal
    refine ⟨?_, Sᗮ.sub_mem (Sᗮ.starProjection_apply_mem x) (Submodule.orthogonal_le hle hz)⟩
    change y - Uᗮ.starProjection y ∈ U
    rw [Submodule.starProjection_orthogonal_val, sub_sub_cancel]
    exact U.starProjection_apply_mem y

/-- The two-step group agrees with the original group at the cumulative cut. -/
theorem projected_suffix (hB : Function.Injective B) (htj : t + j ≤ m) :
    projectedGroup (projectedGroup L (flag B t)) (flag (suffix B t) j) =
      projectedGroup L (flag B (t + j)) := by
  apply SetLike.coe_injective
  rw [coe_projectedGroup, coe_projectedGroup, projected, coe_projectedGroup,
    projected, projected, Set.image_image]
  exact congrArg (fun f : E → E => f '' (L : Set E)) (funext (project_suffix B hB htj))

/-- The minimum and hence the HKZ test at every remaining column are
unchanged by passage to the projected basis. -/
theorem suffix_twoHKZ (hB : Function.Injective B) (hHKZ : TwoHKZ L B) (t : ℕ) :
    TwoHKZ (projectedGroup L (flag B t)) (suffix B t) := by
  intro a
  have hmin : suffixMinimum (projectedGroup L (flag B t)) (suffix B t) a =
      suffixMinimum L B (offset t a) := by
    unfold suffixMinimum
    rw [← coe_projectedGroup, projected_suffix L B hB (offset t a).isLt.le]
    rfl
  have h := hHKZ (offset t a)
  rw [project_column_eq_gs] at h
  rw [project_column_eq_gs, gramSchmidt_suffix, hmin]
  exact h

end CVPRelease.Next
