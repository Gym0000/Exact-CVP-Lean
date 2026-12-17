import ExactCVP.ReleaseProjectorCoordinates

/-!
# A rational formulation of the reduction hypothesis

The factor of four is the square of the approximation factor. Quantification
over integer vectors is a property of the input basis, not an extra parameter
or a procedure for finding a reduced basis.
-/

namespace CVPRelease.Projector

open CVP.FixedMoves (Ambient)
open CVP.FlagBasis CVP.RankGap
open CVP.ListCard (groupOf)
open CVPBase CVPBase.Distance InnerProductSpace RationalChart ShortRank

variable {p m : ℕ} (A : Spec.Basis p m)

/-- Factor-two HKZ on the given columns, stated only in rational arithmetic. -/
def Reduced : Prop :=
  ∀ i : Fin m, ∀ z : Fin (m - i.val) → ℤ, z ≠ 0 →
    squares A i ≤ 4 * squared (image A i.val) 0 z

theorem point_eq_latticeMap (z : Fin m → ℤ) : Exact.point A z = latticeMap A z :=
  Exact.point_eq A z

theorem cast_squared_zero (z : Fin m → ℤ) :
    (squared A 0 z : ℝ) = ‖Shear.evalInt (columnMap A) z‖ ^ 2 := by
  rw [evalInt_point, Isometry.point_norm_sq]

theorem reduced_bound_iff (i : Fin m) (z : Fin (m - i.val) → ℤ) :
    squares A i ≤ 4 * squared (image A i.val) 0 z ↔
      ‖gramSchmidt ℝ (column (columnMap A)) i‖ / 2 ≤
        ‖Shear.evalInt (columnMap (image A i.val)) z‖ := by
  rw [← Rat.cast_le (K := ℝ), cast_squares, gsSquared, real_inner_self_eq_norm_sq,
    Rat.cast_mul, Rat.cast_ofNat, cast_squared_zero, div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) zero_le_two), mul_pow,
    show (2 : ℝ)^2 = 4 by norm_num, mul_comm _ (4 : ℝ)]

/-- The integer test is necessary and sufficient for the geometric reduction
hypothesis. Full rank ensures a nonzero tuple gives a nonzero image point. -/
theorem reduced_iff_twoHKZ (hA : LinearIndependent ℚ A.col) :
    Reduced A ↔ TwoHKZ (groupOf A) (columnMap A) := by
  rw [twoHKZ_iff _ _ (columnMap_injective A hA) (groupOf_lattice A)]
  constructor
  · intro h i y hy hne
    change y ∈ projectedGroup (groupOf A) (flag (columnMap A) i.val) at hy
    rw [← groupOf_image, ← latticeGroup_eq] at hy
    obtain ⟨z, rfl⟩ := hy
    exact (reduced_bound_iff A i z).mp (h i z (fun hz => hne (by rw [hz, map_zero])))
  · intro h i z hz
    apply (reduced_bound_iff A i z).mpr
    apply h i
    · rw [← coe_projectedGroup, ← groupOf_image, ← latticeGroup_eq]
      exact ⟨z, rfl⟩
    · exact (map_ne_zero_iff _ (Shear.evalInt_injective _
        (columnMap_injective _ (image_independent A hA i.val)))).mpr hz

theorem image_reduced (hA : LinearIndependent ℚ A.col) (h : Reduced A) (k : ℕ) :
    Reduced (image A k) :=
  (reduced_iff_twoHKZ _ (image_independent A hA k)).mpr
    (image_twoHKZ A hA ((reduced_iff_twoHKZ A hA).mp h) k)

/-- The recursive input conditions, all on the rational matrix and the original budget. -/
structure Ready (A : Spec.Basis p m) (n : ℕ) : Prop where
  independent : LinearIndependent ℚ A.col
  reduced : Reduced A
  budget : m ≤ n

variable {A} {n : ℕ}

theorem Ready.twoHKZ (h : Ready A n) : TwoHKZ (groupOf A) (columnMap A) :=
  (reduced_iff_twoHKZ A h.independent).mp h.reduced

theorem Ready.image (h : Ready A n) (k : ℕ) : Ready (image A k) n :=
  ⟨image_independent A h.independent k, image_reduced A h.independent h.reduced k,
    (Nat.sub_le m k).trans h.budget⟩

theorem Ready.suffix_spec (h : Ready A n) (k : ℕ) :
    Next.SuffixSpec (groupOf A) (columnMap A) (squares A) k :=
  Next.suffix_spec _ _ _ (columnMap_injective A h.independent) (groupOf_lattice A)
    h.twoHKZ (cast_squares A) k

#print axioms Reduced
#print axioms point_eq_latticeMap
#print axioms cast_squared_zero
#print axioms reduced_bound_iff
#print axioms reduced_iff_twoHKZ
#print axioms image_reduced
#print axioms Ready.twoHKZ
#print axioms Ready.image
#print axioms Ready.suffix_spec

end CVPRelease.Projector
