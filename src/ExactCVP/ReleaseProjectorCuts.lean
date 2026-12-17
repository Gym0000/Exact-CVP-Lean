import ExactCVP.ReleaseProjectorReduction

/-!
# Consecutive cuts in fixed row coordinates

All identities in this file work for arbitrary natural cut lengths. Flags
saturate when a cut reaches the last column. The residual of an off-span
target need not vanish at that point.
-/

namespace CVPRelease.Projector

open CVP.FixedMoves (Ambient)
open CVP.FlagBasis CVP.RankGap
open CVP.ListCard (groupOf)
open CVPBase RationalChart ShortRank
open scoped InnerProductSpace

variable {p m : ℕ} (A : Spec.Basis p m)

/-- The actual rational column lattice is the orthogonal quotient. -/
theorem columnLattice_image (k : ℕ) :
    columnLattice (image A k) = orthogonalQuotient (columnLattice A) (prefixLattice A k) := by
  ext x
  rw [mem_columnLattice, mem_orthogonalQuotient]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨suffixLift A k v, mem_columnLattice.mpr ⟨ChartBasis.concat m (0 : Fin k → ℤ) v,
      (point_eq_latticeMap A _).symm⟩, ?_⟩
    rw [← projectOff_eq, ← point_image, point_eq_latticeMap]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := mem_columnLattice.mp hy
    refine ⟨z ∘ Pick.offset k, ?_⟩
    rw [← point_eq_latticeMap, ← project_point, point_eq_latticeMap, projectOff_eq]

/-- Projecting the longer prefix onto the complement of the shorter one
spans exactly the flag for the second cut. No independence is required. -/
theorem flag_image (k l : ℕ) :
    flag (columnMap (image A k)) l =
      flag (columnMap A) (k + l) ⊓ (flag (columnMap A) k)ᗮ := by
  rw [columnMap_image]
  let B := columnMap A
  let S := flag B k
  let U := flag B (k + l)
  let W := flag (Pick.suffix B k) l
  have hSU : S ≤ U := flag_mono B (Nat.le_add_right k l)
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    rw [Pick.column_suffix]
    refine ⟨?_, Sᗮ.starProjection_apply_mem _⟩
    rw [Submodule.starProjection_orthogonal_val]
    exact U.sub_mem (Submodule.subset_span ⟨Pick.offset k j, Nat.add_lt_add_left hj k, rfl⟩)
      (hSU (S.starProjection_apply_mem _))
  · have hmap : U ≤ W.comap Sᗮ.starProjection.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, hi, rfl⟩
      change Sᗮ.starProjection (column B i) ∈ W
      change i.val < k + l at hi
      rcases lt_or_ge i.val k with h | h
      · have hc : column B i ∈ S := Submodule.subset_span ⟨i, h, rfl⟩
        rw [Submodule.starProjection_orthogonal_apply_eq_zero hc]
        exact W.zero_mem
      · let j : Fin (m - k) := ⟨i.val - k, by omega⟩
        have he : Pick.offset k j = i := Fin.ext (Nat.add_sub_of_le h)
        refine Submodule.subset_span ⟨j, show i.val - k < l by omega, ?_⟩
        rw [Pick.column_suffix, he]
    intro x hx
    have h : Sᗮ.starProjection x ∈ W := hmap hx.1
    rwa [Submodule.starProjection_eq_self_iff.mpr hx.2] at h

/-- Collapse the two real projections on every ambient vector. -/
theorem project_image (k l : ℕ) (x : Ambient p) :
    (flag (columnMap (image A k)) l)ᗮ.starProjection
      ((flag (columnMap A) k)ᗮ.starProjection x) =
        (flag (columnMap A) (k + l))ᗮ.starProjection x := by
  let S := flag (columnMap A) k
  let U := flag (columnMap A) (k + l)
  let y := Sᗮ.starProjection x
  have hSU : S ≤ U := flag_mono _ (Nat.le_add_right k l)
  have hz : Uᗮ.starProjection y ∈ Uᗮ := Uᗮ.starProjection_apply_mem y
  rw [flag_image]
  refine Eq.trans ?_ (FlagWindow.project_nested hSU x)
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact Submodule.orthogonal_le inf_le_left hz
  · apply Submodule.le_orthogonal_orthogonal
    refine ⟨?_, Sᗮ.sub_mem (Sᗮ.starProjection_apply_mem x) (Submodule.orthogonal_le hSU hz)⟩
    change y - Uᗮ.starProjection y ∈ U
    rw [Submodule.starProjection_orthogonal_val, sub_sub_cancel]
    exact U.starProjection_apply_mem y

/-- The two rational target computations agree entry for entry. -/
theorem projectOff_image (k l : ℕ) (x : Fin p → ℚ) :
    projectOff (image A k) l (projectOff A k x) = projectOff A (k + l) x := by
  apply euclideanEmbedding_injective
  rw [embed_target, embed_target, embed_target, project_image]

/-- Composition on the original group of distinct lattice points. -/
theorem projectedGroup_image (k l : ℕ) :
    projectedGroup (projectedGroup (groupOf A) (flag (columnMap A) k))
      (flag (columnMap (image A k)) l) = projectedGroup (groupOf A) (flag (columnMap A) (k+l)) := by
  apply SetLike.coe_injective
  rw [coe_projectedGroup, coe_projectedGroup, projected, coe_projectedGroup,
    projected, projected, Set.image_image]
  exact congrArg (fun f : Ambient p → Ambient p => f '' (groupOf A : Set (Ambient p)))
    (funext (project_image A k l))

theorem groupOf_image_image (k l : ℕ) :
    groupOf (image (image A k) l) = groupOf (image A (k+l)) := by
  rw [groupOf_image, groupOf_image, groupOf_image, projectedGroup_image]

/-- The cast changes only the proof of the number of remaining columns. -/
theorem offset_offset (k l : ℕ) (j : Fin (m - k - l)) :
    Pick.offset k (Pick.offset l j) = Pick.offset (k + l) (Fin.cast (Nat.sub_sub m k l) j) :=
  Fin.ext (Nat.add_assoc k l j.val).symm

/-- The matrices themselves agree, with the order-preserving index transport. -/
theorem image_image (k l : ℕ) :
    image (image A k) l = (image A (k + l)).submatrix id (Fin.cast (Nat.sub_sub m k l)) := by
  apply Matrix.ext
  intro r j
  change (image (image A k) l).col j r =
    (image A (k + l)).col (Fin.cast (Nat.sub_sub m k l) j) r
  rw [col_image, col_image, col_image, projectOff_image, offset_offset]

theorem squares_image_image (k l : ℕ) (j : Fin (m - k - l)) :
    squares (image (image A k) l) j =
      squares (image A (k + l)) (Fin.cast (Nat.sub_sub m k l) j) := by
  rw [squares_image, squares_image, squares_image, Pick.suffixData, Pick.suffixData,
    Pick.suffixData, offset_offset]

private theorem reindex_lattice {a b : ℕ} (h : a = b) (C : Spec.Basis p b) :
    columnLattice (C.submatrix id (Fin.cast h)) = columnLattice C := by
  subst b
  rfl

theorem columnLattice_image_image (k l : ℕ) :
    columnLattice (image (image A k) l) = columnLattice (image A (k + l)) := by
  rw [image_image, reindex_lattice]

/-- The original suffix tuple evaluates to exactly the same point after both cuts. -/
theorem point_image_image (k l : ℕ) (v : Fin (m - (k+l)) → ℤ) :
    Exact.point (image (image A k) l) (v ∘ Fin.cast (Nat.sub_sub m k l)) =
      Exact.point (image A (k+l)) v := by
  have hp {a b : ℕ} (h : a = b) (C : Spec.Basis p b) (z : Fin b → ℤ) :
      Exact.point (C.submatrix id (Fin.cast h)) (z ∘ Fin.cast h) = Exact.point C z := by
    subst b
    rfl
  rw [image_image, hp]

/-- The exact CVP score, including ties, is unchanged by collapsing two cuts. -/
theorem squared_image_image (k l : ℕ) (x : Fin p → ℚ) (v : Fin (m - (k+l)) → ℤ) :
    Distance.squared (image (image A k) l) (projectOff (image A k) l (projectOff A k x))
      (v ∘ Fin.cast (Nat.sub_sub m k l)) =
    Distance.squared (image A (k+l)) (projectOff A (k+l) x) v := by
  have hs {a b : ℕ} (h : a = b) (C : Spec.Basis p b) (t : Fin p → ℚ) (z : Fin b → ℤ) :
      Distance.squared (C.submatrix id (Fin.cast h)) t (z ∘ Fin.cast h) =
        Distance.squared C t z := by
    subst b
    rfl
  rw [projectOff_image, image_image, hs]

#print axioms columnLattice_image
#print axioms flag_image
#print axioms project_image
#print axioms projectOff_image
#print axioms projectedGroup_image
#print axioms groupOf_image_image
#print axioms offset_offset
#print axioms image_image
#print axioms squares_image_image
#print axioms columnLattice_image_image
#print axioms point_image_image
#print axioms squared_image_image

end CVPRelease.Projector
