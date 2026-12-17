import ExactCVP.ReleaseShortRankCut

/-!
# The projected group

The projection kernel on the lattice is the saturated slice. Computing
rank over the integers permits rank-nullity even for a general subspace,
where the projected group need not be discrete.
-/

noncomputable section
namespace CVPRelease.ShortRank

open CVP.FlagBasis CVP.RankGap InnerProductSpace
open CVP.ParityMass.Discrete (rank)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : AddSubgroup E) (S : Submodule ℝ E) {m k : ℕ}
    (B : (Fin m → ℝ) →ₗ[ℝ] E)

/-- The subgroup whose underlying set is CVP's distinct-point projection. -/
def projectedGroup : AddSubgroup E :=
  L.map Sᗮ.starProjection.toLinearMap.toAddMonoidHom

theorem coe_projectedGroup : (projectedGroup L S : Set E) = projected L S := rfl

/-- Integral rank-nullity for the restricted orthogonal projection. -/
theorem rank_projected_add_rank_slice [DiscreteTopology L] :
    rank (projectedGroup L S) + rank (slice L S) = rank L := by
  let _ : DiscreteTopology L.toIntSubmodule := ‹DiscreteTopology L›
  let p := Sᗮ.starProjection.toLinearMap.toAddMonoidHom.toIntLinearMap.domRestrict L.toIntSubmodule
  let e : LinearMap.ker p ≃ₗ[ℤ] (slice L S).toIntSubmodule :=
    { toFun := fun x => ⟨x.val.val, x.val.property, (projection_eq_zero_iff S _).mp x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, (projection_eq_zero_iff S _).mpr x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h := (LinearMap.ker p).finrank_quotient_add_finrank
  rw [p.quotKerEquivRange.finrank_eq, e.finrank_eq] at h
  unfold p at h
  rw [LinearMap.range_domRestrict] at h
  exact h

/-- On an ordered lattice flag the projected rank is exactly the suffix length. -/
theorem rank_projected_flag [DiscreteTopology L] (hB : Function.Injective B)
    (hL : (L : Set E) = lattice B) (hk : k ≤ m) :
    rank (projectedGroup L (flag B k)) = m - k := by
  have h := rank_projected_add_rank_slice L (flag B k)
  rw [rank_slice_flag L B hB hL hk, rank_of_basis L B hB hL] at h
  exact Nat.eq_sub_of_add_eq h

/-- A left inverse of the basis map reads the trailing coordinates unchanged
after projection. In particular a sufficiently small image point is zero. -/
theorem projected_flag_discrete (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (k : ℕ) : DiscreteTopology (projectedGroup L (flag B k)) := by
  let D := B.leftInverse
  have hD (z : Fin m → ℝ) : D (B z) = z :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hB) z
  have vanish (x : E) (hx : x ∈ flag B k) (i : Fin m) (hi : k ≤ i.val) : D x i = 0 := by
    have sub : flag B k ≤ LinearMap.range B := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, _, rfl⟩
      exact ⟨_, rfl⟩
    obtain ⟨z, rfl⟩ := sub hx
    rw [hD]
    exact (mem_flag_iff B hB k z).mp hx i hi
  let G := projectedGroup L (flag B k)
  have small (y : E) (hy : y ∈ G) (hs : ‖D y‖ < 1) : y = 0 := by
    change y ∈ projected L (flag B k) at hy
    rw [projected_eq_suffix L B hB hL] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hz0 : z = 0 := by
      funext i
      rcases lt_or_ge i.val k with hi | hi
      · exact hz i hi
      have ht := (pi_norm_lt_iff zero_lt_one).mp hs i
      rw [Submodule.starProjection_orthogonal_val, map_sub, Pi.sub_apply, hD,
        vanish _ ((flag B k).starProjection_apply_mem _) i hi, sub_zero,
        Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at ht
      exact ht
    simp only [hz0, Pi.zero_apply, Int.cast_zero]
    change (flag B k)ᗮ.starProjection (B 0) = 0
    rw [map_zero, map_zero]
  have hc : Continuous (fun y : G => ‖D (y : E)‖) :=
    (D.continuous_of_finiteDimensional.comp continuous_subtype_val).norm
  have he : {y : G | ‖D (y : E)‖ < 1} = {0} := by
    ext y
    exact ⟨fun hy => Subtype.ext (small y y.property hy), by rintro rfl; simp⟩
  rw [discreteTopology_iff_isOpen_singleton_zero, ← he]
  exact isOpen_lt hc continuous_const

/-- The infimum used by the test is achieved by a nonzero suffix vector.
This holds for every ordered lattice basis, independently of the HKZ test. -/
theorem suffixMinimum_attained (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (i : Fin m) : ∃ y ∈ projected L (flag B i.val), y ≠ 0 ∧ ‖y‖ = suffixMinimum L B i := by
  let G := projectedGroup L (flag B i.val)
  let _ : DiscreteTopology G := projected_flag_discrete L B hB hL i.val
  let X := projected L (flag B i.val) \ {0}
  have hc : IsClosed X := isClosed_of_subset_discrete_closed
    (t := (G : Set E)) Set.sdiff_subset DiscreteTopology.isDiscrete
    AddSubgroup.isClosed_of_discreteTopology
  have hx : X.Nonempty := ⟨gramSchmidt ℝ (column B) i,
    ⟨column B i, hL.symm ▸ column_mem_lattice B i, project_column_eq_gs B i⟩,
    gramSchmidt_ne_zero i (columns_independent B hB)⟩
  obtain ⟨y, hy, he⟩ := hc.exists_infDist_eq_dist hx 0
  refine ⟨y, hy.1, hy.2, le_antisymm ?_ (suffixMinimum_le L B i hy.1 hy.2)⟩
  refine le_csInf (hx.image norm) ?_
  rintro _ ⟨z, hz, rfl⟩
  have h : dist 0 y ≤ dist 0 z := he.symm.trans_le (Metric.infDist_le_dist_of_mem hz)
  simpa only [dist_zero_left] using h

/-- The cut at zero gives discreteness of the original lattice itself. -/
theorem discrete_of_basis (hB : Function.Injective B) (hL : (L : Set E) = lattice B) :
    DiscreteTopology L := by
  have he : projectedGroup L (flag B 0) = L := by
    apply SetLike.coe_injective
    rw [coe_projectedGroup]
    simp [projected, flag, Submodule.starProjection_top]
  have h := projected_flag_discrete L B hB hL 0
  rwa [he] at h

end CVPRelease.ShortRank
