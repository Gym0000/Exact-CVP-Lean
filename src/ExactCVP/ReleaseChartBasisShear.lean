import ExactCVP.ReleaseChartBasisData

/-!
# A fixed projection and suffix enumeration for the whole shear family

At any cut past the upper block, every chart uses the very same projected
subgroup and the very same suffix coordinates. Its lifts and directions
are evaluated in the transformed basis.
-/

noncomputable section
namespace CVPRelease.ChartBasis

open CVP.BinaryFiber CVP.CircleKeys CVP.FlagBasis CVP.RankGap Shear ShortRank
open scoped InnerProductSpace Matrix

variable {d m k : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (B : (Fin (15*d+m) → ℝ) →ₗ[ℝ] E)
    (hB : Function.Injective B) (hk : k ≤ 15*d+m)
    (M : Maps (15*d) m) (J : ℕ) (hcut : 15*d ≤ k)

include hcut in
/-- Equality of subgroups, with each basis using its own flag. -/
theorem projectedGroup_shear :
    projectedGroup (latticeGroup (transform B (T M J))) (flag (transform B (T M J)) k) =
      projectedGroup (latticeGroup B) (flag B k) :=
  SetLike.coe_injective (projected_transform B M J hcut)

include hcut in
theorem projectedGroup_shear_fixed :
    projectedGroup (latticeGroup (transform B (T M J))) (flag B k) =
      projectedGroup (latticeGroup B) (flag B k) :=
  SetLike.coe_injective (project_lattice B M J hcut)

/-- Identifying the subgroups by equality also identifies the complete
additive enumerations, with no permutation of the suffix indices. -/
theorem suffixEquiv_shear :
    (suffixEquiv (transform B (T M J)) (transform_T_injective B M J hB) hk).trans
      (AddEquiv.addSubgroupCongr (projectedGroup_shear B M J hcut)) =
        suffixEquiv B hB hk := by
  apply AddEquiv.ext
  intro u
  apply Subtype.ext
  rw [AddEquiv.trans_apply, AddEquiv.addSubgroupCongr_apply, suffixEquiv_apply, suffixEquiv_apply]
  change project (transform B (T M J)) k _ = project B k _
  rw [project_transform, project_evalInt B M J hcut]

include hcut in
/-- A full coefficient tuple in any transformed basis projects to the
original enumeration of its suffix. -/
theorem project_sheared_suffix (x : Fin (15*d+m) → ℤ) :
    (flag B k)ᗮ.starProjection (evalInt (transform B (T M J)) x) =
      (suffixEquiv B hB hk (suffixCoeffs hk x) : E) :=
  (project_evalInt B M J hcut x).trans (project_evalInt_suffix B hB hk x)

/-- Only the lattice being charted depends on the matrix and level.
The projected point is decoded using the unsheared basis. -/
def shearedData : Chart.Data (latticeGroup (transform B (T M J)))
    (projectedGroup (latticeGroup B) (flag B k)) (flag B k) k :=
  dataOfSuffix _ (transform_T_injective B M J hB) hk (suffixEquiv B hB hk)
    (flag_transform B M J k) (project_sheared_suffix B hB hk M J hcut)

theorem sheared_directions (z : Fin k → ℤ) :
    ((shearedData B hB hk M J hcut).directions z : E) =
      evalInt (transform B (T M J)) (concat (15*d+m) z 0) :=
  dataOfSuffix_directions _ (transform_T_injective B M J hB) hk _
    (flag_transform B M J k) (project_sheared_suffix B hB hk M J hcut) z

theorem sheared_directions_single (i : Fin k) :
    ((shearedData B hB hk M J hcut).directions (Pi.single i 1) : E) =
      column (transform B (T M J)) (i.castLE hk) := by
  rw [sheared_directions, concat_single_prefix hk, evalInt_single]

variable (p : projectedGroup (latticeGroup B) (flag B k))

theorem sheared_representative :
    ((shearedData B hB hk M J hcut).representative p : E) =
      evalInt (transform B (T M J))
        (concat (15*d+m) (0 : Fin k → ℤ) ((suffixEquiv B hB hk).symm p)) := rfl

/-- Zero prefix in the transformed coordinates, with the original suffix. -/
theorem sheared_coords_representative :
    coords _ (transform_T_injective B M J hB) ((shearedData B hB hk M J hcut).representative p) =
      concat (15*d+m) (0 : Fin k → ℤ) ((suffixEquiv B hB hk).symm p) :=
  coords_zeroPrefixLift _ (transform_T_injective B M J hB) (suffixEquiv B hB hk) p

theorem sheared_representative_iff (y : latticeGroup (transform B (T M J))) :
    y = (shearedData B hB hk M J hcut).representative p ↔
      (flag B k)ᗮ.starProjection (y : E) = (p : E) ∧
        ∀ i : Fin (15*d+m), i.val < k → coords _ (transform_T_injective B M J hB) y i = 0 :=
  dataOfSuffix_representative_iff _ (transform_T_injective B M J hB) hk _
    (flag_transform B M J k) (project_sheared_suffix B hB hk M J hcut) p y

theorem sheared_coords_split (z : Fin k → ℤ) :
    coords _ (transform_T_injective B M J hB) ((shearedData B hB hk M J hcut).split (p, z)) =
      concat (15*d+m) z ((suffixEquiv B hB hk).symm p) :=
  dataOfSuffix_coords_split _ (transform_T_injective B M J hB) hk _
    (flag_transform B M J k) (project_sheared_suffix B hB hk M J hcut) p z

theorem sheared_split_apply (z : Fin k → ℤ) :
    ((shearedData B hB hk M J hcut).split (p, z) : E) =
      transform B (T M J) (fun i => (concat (15*d+m) z ((suffixEquiv B hB hk).symm p) i : ℝ)) :=
  dataOfSuffix_split _ (transform_T_injective B M J hB) hk _
    (flag_transform B M J k) (project_sheared_suffix B hB hk M J hcut) p z

/-- The same integer suffix is valid at every level. Evaluation in the
original basis uses the executable action of the shear on coefficients. -/
theorem sheared_split_suffixEquiv (u : Fin (15*d+m-k) → ℤ) (z : Fin k → ℤ) :
    ((shearedData B hB hk M J hcut).split (suffixEquiv B hB hk u, z) : E) =
      B (fun i => (applyT M J (concat (15*d+m) z u) i : ℝ)) := by
  rw [sheared_split_apply, AddEquiv.symm_apply_apply, transform_int, applyT_eq]

theorem sheared_split_symm (y : latticeGroup (transform B (T M J))) :
    (shearedData B hB hk M J hcut).split.symm y =
      (suffixEquiv B hB hk (suffixCoeffs hk (coords _ (transform_T_injective B M J hB) y)),
        prefixCoeffs hk (coords _ (transform_T_injective B M J hB) y)) :=
  dataOfSuffix_split_symm _ (transform_T_injective B M J hB) hk _
    (flag_transform B M J k) (project_sheared_suffix B hB hk M J hcut) y

/-- Even before enlarging to the full cut, the change in the lift is an
integer combination of the first `15*d` columns of the original basis. -/
theorem representative_sub_mem_integerPrefix :
    ((shearedData B hB hk M J hcut).representative p : E) -
      ((data B hB hk).representative p : E) ∈ integerPrefix B (15*d) :=
  sub_mem_integerPrefix B M J (concat (15*d+m) (0 : Fin k → ℤ) ((suffixEquiv B hB hk).symm p))

/-- Two matrices and levels can use the same point of the image subgroup.
Their representatives differ inside the original saturated prefix. -/
theorem representatives_sub_mem_slice (N : Maps (15*d) m) (I : ℕ) :
    ((shearedData B hB hk M J hcut).representative p : E) -
      ((shearedData B hB hk N I hcut).representative p : E) ∈
        slice (latticeGroup B) (flag B k) := by
  have delta (A : Maps (15*d) m) (r : ℕ) :
      ((shearedData B hB hk A r hcut).representative p : E) -
        ((data B hB hk).representative p : E) ∈ slice (latticeGroup B) (flag B k) := by
    have h := representative_sub_mem_integerPrefix B hB hk A r hcut p
    rw [integerPrefix_eq_inter B hB] at h
    exact ⟨h.1, flag_mono B hcut h.2⟩
  simpa only [sub_sub_sub_cancel_right] using
    (slice (latticeGroup B) (flag B k)).sub_mem (delta M J) (delta N I)

end CVPRelease.ChartBasis
