import ExactCVP.ReleaseProjectorCuts

/-!
# Endpoint cuts and iteration

Bundling the number of columns with the matrix and target gives ordinary
equality of recursive inputs. In particular, users of `Problem.cut_cut`
do not have to manipulate casts between the two suffix lengths.
-/

namespace CVPRelease.Projector

open CVP.FixedMoves (Ambient)
open CVP.FlagBasis
open CVP.ListCard (groupOf)
open CVPBase RationalChart ShortRank
open scoped InnerProductSpace

variable {p m k l n : ℕ} (A : Spec.Basis p m)

theorem projectOff_zero (x : Fin p → ℚ) : projectOff A 0 x = x := by
  apply euclideanEmbedding_injective
  rw [embed_target]
  simp [flag, Submodule.starProjection_top]

theorem image_zero : image A 0 = A := by
  apply Matrix.ext
  intro r j
  change (image A 0).col j r = A.col j r
  rw [col_image, projectOff_zero, show Pick.offset 0 j = j from Fin.ext (Nat.zero_add j.val)]

theorem image_of_le (hk : m ≤ k) : image A k = 0 := by
  apply Matrix.ext
  intro r j
  exact False.elim ((Nat.not_lt_zero j.val) (by simpa only [Nat.sub_eq_zero_of_le hk] using j.isLt))

theorem groupOf_image_of_le (hk : m ≤ k) : groupOf (image A k) = ⊥ := by
  rw [← latticeGroup_eq]
  apply eq_bot_iff.mpr
  rintro _ ⟨z, rfl⟩
  have hz : z = 0 := by
    funext j
    have := j.isLt
    omega
  rw [hz, map_zero]
  exact AddSubgroup.zero_mem _

theorem groupOf_image_full : groupOf (image A m) = ⊥ := groupOf_image_of_le A le_rfl

/-- A full cut removes exactly the component in the column span. -/
theorem projectOff_full_eq_zero_iff (x : Fin p → ℚ) :
    projectOff A m x = 0 ↔ euclideanEmbedding x ∈ flag (columnMap A) m := by
  rw [← map_eq_zero_iff _ euclideanEmbedding_injective, embed_target, projection_eq_zero_iff]

theorem projectOff_of_le (hk : m ≤ k) (x : Fin p → ℚ) :
    projectOff A k x = projectOff A m x := by
  have h : {i : Fin m | i.val < k} = {i : Fin m | i.val < m} :=
    Set.ext fun i => iff_of_true (i.isLt.trans_le hk) i.isLt
  apply euclideanEmbedding_injective
  rw [embed_target, embed_target, flag, flag, h]

/-- After the full cut, the remaining target is fixed by all subsequent cuts. -/
theorem projectOff_after_full (l : ℕ) (x : Fin p → ℚ) :
    projectOff (image A m) l (projectOff A m x) = projectOff A m x := by
  rw [projectOff_image, projectOff_of_le A (Nat.le_add_right m l)]

/-- Successive chart enumerations agree with the single chart at the sum of the cuts. -/
theorem suffixEquiv_image (hA : LinearIndependent ℚ A.col) (hkl : k + l ≤ m)
    (v : Fin (m - (k+l)) → ℤ) :
    (ChartBasis.suffixEquiv (columnMap (image A k))
      (columnMap_injective _ (image_independent A hA k)) (show l ≤ m - k by omega)
        (v ∘ Fin.cast (Nat.sub_sub m k l)) : Ambient p) =
    (ChartBasis.suffixEquiv (columnMap A) (columnMap_injective A hA) hkl v : Ambient p) := by
  rw [← embed_point_image (image A k) (image_independent A hA k) (show l ≤ m - k by omega),
    ← embed_point_image A hA hkl, point_image_image]

theorem suffixShift_image_image (k l : ℕ) (x : Fin p → ℚ) (v : Fin (m - (k+l)) → ℤ) :
    suffixShift (image A k) l (projectOff A k x) (v ∘ Fin.cast (Nat.sub_sub m k l)) =
      suffixShift A (k+l) x v := by
  rw [suffixShift_image, suffixShift_image, point_image_image, projectOff_image]

/-- A rational CVP input in the same row space throughout a recursion. -/
structure Problem (p : ℕ) where
  cols : ℕ
  basis : Spec.Basis p cols
  target : Fin p → ℚ

namespace Problem

variable (D : Problem p)

/-- Compute both inputs of the next call, without changing ambient coordinates. -/
def cut (k : ℕ) : Problem p :=
  ⟨D.cols - k, image D.basis k, projectOff D.basis k D.target⟩

theorem cut_zero : D.cut 0 = D := by
  rw [cut, image_zero, projectOff_zero]
  rfl

theorem cut_cut (k l : ℕ) : (D.cut k).cut l = D.cut (k+l) := by
  have transport {a b : ℕ} (h : a = b) (C : Spec.Basis p b) (x : Fin p → ℚ) :
      (⟨a, C.submatrix id (Fin.cast h), x⟩ : Problem p) = ⟨b, C, x⟩ := by
    subst b
    rfl
  dsimp only [cut]
  rw [image_image, projectOff_image]
  exact transport _ _ _

/-- Arbitrarily many cuts collapse to their sum, including zeros and overshoots. -/
theorem foldl_cut (ks : List ℕ) : ks.foldl cut D = D.cut ks.sum := by
  induction ks generalizing D with
  | nil => exact D.cut_zero.symm
  | cons k ks ih => rw [List.foldl_cons, ih, cut_cut, List.sum_cons]

theorem ready_cut (h : Ready D.basis n) (k : ℕ) : Ready (D.cut k).basis n :=
  h.image k

theorem ready_foldl (h : Ready D.basis n) (ks : List ℕ) :
    Ready (ks.foldl cut D).basis n := by
  rw [foldl_cut]
  exact D.ready_cut h _

end Problem

#print axioms projectOff_zero
#print axioms image_zero
#print axioms image_of_le
#print axioms groupOf_image_of_le
#print axioms groupOf_image_full
#print axioms projectOff_full_eq_zero_iff
#print axioms projectOff_of_le
#print axioms projectOff_after_full
#print axioms suffixEquiv_image
#print axioms suffixShift_image_image
#print axioms Problem.cut
#print axioms Problem.cut_zero
#print axioms Problem.cut_cut
#print axioms Problem.foldl_cut
#print axioms Problem.ready_cut
#print axioms Problem.ready_foldl

end CVPRelease.Projector
