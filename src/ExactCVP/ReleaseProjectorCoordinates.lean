import ExactCVP.ReleaseProjectorCore

/-!
# Integer coordinates on the projected rational matrix

These identities distinguish equality of subgroups from agreement on the
enumeration of their elements. The identification of subgroups acts as the
identity in the ambient row space.
-/

namespace CVPRelease.Projector

open CVP.FixedMoves (Ambient)
open CVP.FlagBasis CVP.RankGap
open CVP.ListCard (groupOf)
open CVPBase RationalChart ShortRank
open scoped InnerProductSpace

variable {p m k l : ℕ} (A : Spec.Basis p m)

/-- Dropping the initial integer entries commutes with projection of the point. -/
theorem project_point (k : ℕ) (z : Fin m → ℤ) :
    projectOff A k (Exact.point A z) = Exact.point (image A k) (z ∘ Pick.offset k) := by
  apply euclideanEmbedding_injective
  rw [embed_target, ← evalInt_eq, ← evalInt_eq, columnMap_image]
  exact (Next.suffix_apply (columnMap A) k (fun i => (z i : ℝ))).symm

theorem concat_offset (u : Fin k → ℤ) (v : Fin (m - k) → ℤ) :
    ChartBasis.concat m u v ∘ Pick.offset k = v := by
  funext j
  rw [Function.comp_apply, ChartBasis.concat_of_le _ _ _ (Nat.le_add_right k j.val)]
  exact congrArg v (Fin.ext (Nat.add_sub_cancel_left k j.val))

/-- Every prefix gives the same image, with the supplied suffix in order. -/
theorem project_concat (u : Fin k → ℤ) (v : Fin (m - k) → ℤ) :
    projectOff A k (Exact.point A (ChartBasis.concat m u v)) =
      Exact.point (image A k) v := by
  rw [project_point, concat_offset]

theorem point_image (k : ℕ) (v : Fin (m - k) → ℤ) :
    Exact.point (image A k) v = projectOff A k (suffixLift A k v) :=
  (project_concat A (0 : Fin k → ℤ) v).symm

/-- The displacement passed to the recursive call is precisely the chart shift. -/
theorem suffixShift_image (k : ℕ) (x : Fin p → ℚ) (v : Fin (m - k) → ℤ) :
    suffixShift A k x v = Exact.point (image A k) v - projectOff A k x := by
  apply euclideanEmbedding_injective
  rw [suffixShift, displacement_eq, point_image, embed_target, map_sub, map_sub, map_sub,
    embed_target, embed_target]

/-- The actual integer parametrization of a subgroup by the columns of `A`.
Its inverse is for analysis only. Evaluating a tuple uses `Exact.point`. -/
structure Coordinate (A : Spec.Basis p m) (P : AddSubgroup (Ambient p)) where
  v : (Fin m → ℤ) ≃+ P
  point : ∀ z, (v z : Ambient p) = euclideanEmbedding (Exact.point A z)

noncomputable section

variable (hA : LinearIndependent ℚ A.col)

/-- Canonical coordinates on the input matrix group. -/
def coordinate : Coordinate A (groupOf A) where
  v := (Shear.coords (columnMap A) (columnMap_injective A hA)).symm.trans
    (AddEquiv.addSubgroupCongr (latticeGroup_eq A))
  point := evalInt_eq A

/-- The group equality in the exact form needed for the original chart. -/
theorem image_chart_group (k : ℕ) :
    groupOf (image A k) =
      projectedGroup (Shear.latticeGroup (columnMap A)) (flag (columnMap A) k) := by
  rw [groupOf_image, latticeGroup_eq]

/-- Use the actual coordinates of the new matrix on the projected subgroup. -/
def suffixCoordinate (k : ℕ) : Coordinate (image A k)
    (projectedGroup (Shear.latticeGroup (columnMap A)) (flag (columnMap A) k)) where
  v := (coordinate (image A k) (image_independent A hA k)).v.trans
    (AddEquiv.addSubgroupCongr (image_chart_group A k))
  point := evalInt_eq (image A k)

variable (hk : k ≤ m)

theorem embed_point_image (v : Fin (m - k) → ℤ) :
    euclideanEmbedding (Exact.point (image A k) v) =
      (ChartBasis.suffixEquiv (columnMap A) (columnMap_injective A hA) hk v : Ambient p) := by
  rw [point_image, embed_suffixPoint A hA hk]

/-- The point constructor used by the CVP lattice has the same enumeration. -/
theorem point_eq_suffixEquiv (v : Fin (m - k) → ℤ) :
    CVP.FixedMoves.point (image A k) v =
      (ChartBasis.suffixEquiv (columnMap A) (columnMap_injective A hA) hk v : Ambient p) := by
  rw [← evalInt_point, evalInt_eq, embed_point_image A hA hk]

/-- The enumerations agree as additive equivalences, with no change of integer basis. -/
theorem suffixCoordinate_v :
    (suffixCoordinate A hA k).v =
      ChartBasis.suffixEquiv (columnMap A) (columnMap_injective A hA) hk := by
  apply AddEquiv.ext
  intro v
  exact Subtype.ext (((suffixCoordinate A hA k).point v).trans (embed_point_image A hA hk v))

theorem suffixCoordinate_symm :
    (suffixCoordinate A hA k).v.symm =
      (ChartBasis.suffixEquiv (columnMap A) (columnMap_injective A hA) hk).symm :=
  congrArg AddEquiv.symm (suffixCoordinate_v A hA hk)

/-- The same statement directly for the inverse of the matrix's `Shear.coords`. -/
theorem image_coords_symm :
    (Shear.coords (columnMap (image A k))
      (columnMap_injective _ (image_independent A hA k))).symm.trans
        (AddEquiv.addSubgroupCongr (latticeGroup_image A k)) =
      ChartBasis.suffixEquiv (columnMap A) (columnMap_injective A hA) hk := by
  apply AddEquiv.ext
  intro v
  exact Subtype.ext ((evalInt_eq (image A k) v).trans (embed_point_image A hA hk v))

/-- Reading integer coordinates from any projected point also agrees. -/
theorem image_coords :
    (AddEquiv.addSubgroupCongr (latticeGroup_image A k)).symm.trans
      (Shear.coords (columnMap (image A k)) (columnMap_injective _ (image_independent A hA k))) =
        (ChartBasis.suffixEquiv (columnMap A) (columnMap_injective A hA) hk).symm :=
  congrArg AddEquiv.symm (image_coords_symm A hA hk)

theorem suffixCoordinate_projectedPoint (z : Fin m → ℤ) :
    (suffixCoordinate A hA k).v.symm (ChartBasis.projectedPoint (columnMap A) k z) =
      ChartBasis.suffixCoeffs hk z := by
  rw [suffixCoordinate_symm A hA hk, ChartBasis.suffixEquiv_symm_projectedPoint]

theorem suffixCoordinate_single (j : Fin (m - k)) :
    ((suffixCoordinate A hA k).v (Pi.single j 1) : Ambient p) =
      (flag (columnMap A) k)ᗮ.starProjection (column (columnMap A) (Pick.offset k j)) := by
  rw [(suffixCoordinate A hA k).point, ← evalInt_eq, ChartBasis.evalInt_single,
    columnMap_image, Pick.column_suffix]

/-- Directions at a further cut are precisely the initial block of the
original suffix enumeration. This also identifies every integer combination. -/
theorem image_directions (hl : l ≤ m - k) (u : Fin l → ℤ) :
    (ChartBasis.directions (columnMap (image A k))
      (columnMap_injective _ (image_independent A hA k)) hl u : Ambient p) =
      (ChartBasis.suffixEquiv (columnMap A) (columnMap_injective A hA) hk
        (ChartBasis.concat (m - k) u 0) : Ambient p) := by
  rw [ChartBasis.directions_apply, evalInt_eq, embed_point_image A hA hk]

/-- A unit direction at the second chart has the corresponding projected column. -/
theorem image_direction_single (hl : l ≤ m - k) (j : Fin l) :
    (ChartBasis.directions (columnMap (image A k))
      (columnMap_injective _ (image_independent A hA k)) hl (Pi.single j 1) : Ambient p) =
      (flag (columnMap A) k)ᗮ.starProjection
        (column (columnMap A) (Pick.offset k (j.castLE hl))) := by
  rw [ChartBasis.directions_single, columnMap_image, Pick.column_suffix]

end

#print axioms project_point
#print axioms concat_offset
#print axioms project_concat
#print axioms point_image
#print axioms suffixShift_image
#print axioms coordinate
#print axioms image_chart_group
#print axioms suffixCoordinate
#print axioms embed_point_image
#print axioms point_eq_suffixEquiv
#print axioms suffixCoordinate_v
#print axioms suffixCoordinate_symm
#print axioms image_coords_symm
#print axioms image_coords
#print axioms suffixCoordinate_projectedPoint
#print axioms suffixCoordinate_single
#print axioms image_directions
#print axioms image_direction_single

end CVPRelease.Projector
