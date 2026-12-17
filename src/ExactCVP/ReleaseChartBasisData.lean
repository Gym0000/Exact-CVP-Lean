import ExactCVP.ReleaseChartBasisCoordinates

/-!
# A chart from ordered columns

The constructor `dataOfSuffix` separates the lattice used to lift a point
from the enumeration of projected points. The ordinary chart `data` uses
the basis itself for both. A shear can instead keep the original enumeration.
-/

noncomputable section
namespace CVPRelease.ChartBasis

open CVP.FlagBasis CVP.RankGap Shear ShortRank
open scoped InnerProductSpace

variable {n k : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : (Fin n → ℝ) →ₗ[ℝ] E)
    (hB : Function.Injective B) (hk : k ≤ n)

section Shared

variable {P : AddSubgroup E} {S : Submodule ℝ E} (e : (Fin (n-k) → ℤ) ≃+ P)

/-- Decode the suffix, pad it by zeros on the left, and evaluate in the
specified basis. This is additive even before checking the projection. -/
def zeroPrefixLift : P →+ latticeGroup B where
  toFun p := (coords B hB).symm (concat n (0 : Fin k → ℤ) (e.symm p))
  map_zero' := by rw [map_zero, concat_zero_zero, map_zero]
  map_add' p q := by rw [map_add e.symm, ← map_add (coords B hB).symm, ← concat_add, zero_add]

theorem zeroPrefixLift_apply (p : P) :
    (zeroPrefixLift B hB e p : E) = evalInt B (concat n (0 : Fin k → ℤ) (e.symm p)) := rfl

theorem coords_zeroPrefixLift (p : P) :
    coords B hB (zeroPrefixLift B hB e p) = concat n (0 : Fin k → ℤ) (e.symm p) :=
  (coords B hB).apply_symm_apply _

variable [FiniteDimensional ℝ E] (hS : flag B k = S)
    (he : ∀ x, Sᗮ.starProjection (evalInt B x) = (e (suffixCoeffs hk x) : E))

/-- Make a chart with a specified enumeration of the image. The equality
`he` checks the enumeration on all columns and their integer combinations. -/
def dataOfSuffix : Chart.Data (latticeGroup B) P S k where
  onto := by
    rintro _ ⟨x, rfl⟩
    rw [he]
    exact (e _).property
  representative := zeroPrefixLift B hB e
  projects p := by
    rw [zeroPrefixLift_apply, he, suffixCoeffs_concat, AddEquiv.apply_symm_apply]
  directions := hS ▸ directions B hB hk

theorem dataOfSuffix_directions (z : Fin k → ℤ) :
    ((dataOfSuffix B hB hk e hS he).directions z : E) = evalInt B (concat n z 0) := by
  subst S
  rfl

/-- The representative is the unique lift whose first `k` coefficients
in the lifting basis vanish. -/
theorem dataOfSuffix_representative_iff (p : P) (y : latticeGroup B) :
    y = (dataOfSuffix B hB hk e hS he).representative p ↔
      Sᗮ.starProjection (y : E) = (p : E) ∧
        ∀ i : Fin n, i.val < k → coords B hB y i = 0 := by
  constructor
  · rintro rfl
    refine ⟨(dataOfSuffix B hB hk e hS he).projects p, ?_⟩
    apply (prefixCoeffs_eq_zero_iff hk _).mp
    change prefixCoeffs hk (coords B hB (zeroPrefixLift B hB e p)) = 0
    rw [coords_zeroPrefixLift, prefixCoeffs_concat]
  · rintro ⟨hp, hz⟩
    have h : e (suffixCoeffs hk (coords B hB y)) = p := by
      apply Subtype.ext
      rw [← he, evalInt_coords, hp]
    apply (coords B hB).injective
    change _ = coords B hB (zeroPrefixLift B hB e p)
    rw [coords_zeroPrefixLift, ← h, AddEquiv.symm_apply_apply,
      ← (prefixCoeffs_eq_zero_iff hk _).mpr hz, concat_prefix_suffix]

theorem dataOfSuffix_split (p : P) (z : Fin k → ℤ) :
    ((dataOfSuffix B hB hk e hS he).split (p, z) : E) =
      evalInt B (concat n z (e.symm p)) := by
  change (zeroPrefixLift B hB e p : E) + ((dataOfSuffix B hB hk e hS he).directions z : E) = _
  rw [zeroPrefixLift_apply, dataOfSuffix_directions, ← map_add, concat_blocks]

theorem dataOfSuffix_coords_split (p : P) (z : Fin k → ℤ) :
    coords B hB ((dataOfSuffix B hB hk e hS he).split (p, z)) =
      concat n z (e.symm p) := by
  apply evalInt_injective B hB
  rw [evalInt_coords, dataOfSuffix_split]

/-- The inverse chart reads the suffix and prefix in that order. -/
theorem dataOfSuffix_split_symm (y : latticeGroup B) :
    (dataOfSuffix B hB hk e hS he).split.symm y =
      (e (suffixCoeffs hk (coords B hB y)), prefixCoeffs hk (coords B hB y)) := by
  apply (dataOfSuffix B hB hk e hS he).split.injective
  rw [Equiv.apply_symm_apply]
  apply (coords B hB).injective
  rw [dataOfSuffix_coords_split, AddEquiv.symm_apply_apply, concat_prefix_suffix]

end Shared

variable [FiniteDimensional ℝ E]

/-- Projecting a full vector simply enumerates its trailing tuple. -/
theorem project_evalInt_suffix (x : Fin n → ℤ) :
    (flag B k)ᗮ.starProjection (evalInt B x) = (suffixEquiv B hB hk (suffixCoeffs hk x) : E) := by
  rw [suffixEquiv_apply, project_evalInt_eq_iff B hB hk, suffixCoeffs_concat]

/-- The chart of an injectively presented lattice at a fixed prefix cut. -/
def data : Chart.Data (latticeGroup B) (projectedGroup (latticeGroup B) (flag B k)) (flag B k) k :=
  dataOfSuffix B hB hk (suffixEquiv B hB hk) rfl (project_evalInt_suffix B hB hk)

theorem data_directions : (data B hB hk).directions = directions B hB hk := rfl

theorem data_representative :
    (data B hB hk).representative = zeroPrefixLift B hB (suffixEquiv B hB hk) := rfl

variable (p : projectedGroup (latticeGroup B) (flag B k))

theorem coords_representative :
    coords B hB ((data B hB hk).representative p) =
      concat n (0 : Fin k → ℤ) ((suffixEquiv B hB hk).symm p) :=
  coords_zeroPrefixLift B hB (suffixEquiv B hB hk) p

theorem representative_iff (y : latticeGroup B) :
    y = (data B hB hk).representative p ↔
      (flag B k)ᗮ.starProjection (y : E) = (p : E) ∧
        ∀ i : Fin n, i.val < k → coords B hB y i = 0 :=
  dataOfSuffix_representative_iff B hB hk _ rfl (project_evalInt_suffix B hB hk) p y

theorem representative_zero_prefix (i : Fin n) (hi : i.val < k) :
    coords B hB ((data B hB hk).representative p) i = 0 := by
  rw [coords_representative, concat_of_lt _ _ _ hi]
  rfl

theorem coords_split (z : Fin k → ℤ) :
    coords B hB ((data B hB hk).split (p, z)) = concat n z ((suffixEquiv B hB hk).symm p) :=
  dataOfSuffix_coords_split B hB hk _ rfl (project_evalInt_suffix B hB hk) p z

/-- Explicit evaluation of the chart for an arbitrary projected point. -/
theorem split_apply (z : Fin k → ℤ) :
    ((data B hB hk).split (p, z) : E) =
      B (fun i => (concat n z ((suffixEquiv B hB hk).symm p) i : ℝ)) :=
  dataOfSuffix_split B hB hk _ rfl (project_evalInt_suffix B hB hk) p z

/-- On suffix coordinates the chart evaluates the concatenated vector. -/
theorem split_suffixEquiv (u : Fin (n-k) → ℤ) (z : Fin k → ℤ) :
    ((data B hB hk).split (suffixEquiv B hB hk u, z) : E) =
      B (fun i => (concat n z u i : ℝ)) := by
  rw [split_apply, AddEquiv.symm_apply_apply]

theorem split_symm (y : latticeGroup B) :
    (data B hB hk).split.symm y =
      (suffixEquiv B hB hk (suffixCoeffs hk (coords B hB y)), prefixCoeffs hk (coords B hB y)) :=
  dataOfSuffix_split_symm B hB hk _ rfl (project_evalInt_suffix B hB hk) y

end CVPRelease.ChartBasis
