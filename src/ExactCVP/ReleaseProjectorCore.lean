import ExactCVP.ReleaseRationalChart
import ExactCVP.ReleaseNext

/-!
# Rational data for a projected suffix

Rows always stay in the original ambient space. A cut changes the columns and
the target, and leaves the remaining Gram–Schmidt vectors unchanged.
-/

namespace CVPRelease.Projector

open CVP.FixedMoves (Ambient)
open CVP.FlagBasis CVP.RankGap
open CVP.ListCard (groupOf)
open CVPBase InnerProductSpace RationalChart ShortRank
open scoped InnerProductSpace

/-- The rectangular matrix type used by the rational chart. -/
abbrev Spec.Basis (p m : ℕ) := Matrix (Fin p) (Fin m) ℚ

variable {p m : ℕ} (A : Spec.Basis p m)

/-- Squared Gram–Schmidt lengths in the original column order. -/
def squares (i : Fin m) : ℚ :=
  let g := Exact.gs A i
  Exact.dot g g

/-- Project each surviving column off the first `k` columns, retaining all rows. -/
def image (k : ℕ) : Spec.Basis p (m - k) :=
  fun r j => projectOff A k (fun a => A a (Pick.offset k j)) r

theorem col_image (k : ℕ) (j : Fin (m - k)) :
    (image A k).col j = projectOff A k (A.col (Pick.offset k j)) := rfl

/-- The target may have a component outside the span of the entire matrix. -/
theorem embed_target (k : ℕ) (x : Fin p → ℚ) :
    euclideanEmbedding (projectOff A k x) =
      (flag (columnMap A) k)ᗮ.starProjection (euclideanEmbedding x) :=
  embed_projectOff A k x

/-- Equality of the whole real linear maps, including the empty suffix. -/
theorem columnMap_image (k : ℕ) :
    columnMap (image A k) = Pick.suffix (columnMap A) k := by
  apply (Pi.basisFun ℝ (Fin (m - k))).ext
  intro j
  rw [Pi.basisFun_apply]
  change column (columnMap (image A k)) j = column (Pick.suffix (columnMap A) k) j
  rw [Pick.column_suffix, columnMap_column, columnMap_column, col_image, embed_target]

theorem embed_gs (i : Fin m) :
    euclideanEmbedding (Exact.gs A i) = gramSchmidt ℝ (column (columnMap A)) i := by
  rw [Exact.gs_eq, euclideanEmbedding_rationalGS,
    show column (columnMap A) = euclideanEmbedding ∘ A.col from funext (columnMap_column A)]

theorem squares_eq (i : Fin m) : squares A i = gsLengthSq A i :=
  Exact.lengthSq_eq A i

/-- This is the exact data hypothesis of `Next.step_spec`. -/
theorem cast_squares (i : Fin m) :
    (squares A i : ℝ) = gsSquared (columnMap A) i := by
  change (Exact.dot (Exact.gs A i) (Exact.gs A i) : ℝ) = _
  rw [Exact.dot_eq, ← inner_euclideanEmbedding, embed_gs]
  rfl

/-- Even the rational vectors themselves agree, before taking squared lengths. -/
theorem gs_image (k : ℕ) (j : Fin (m - k)) :
    Exact.gs (image A k) j = Exact.gs A (Pick.offset k j) := by
  apply euclideanEmbedding_injective
  rw [embed_gs, columnMap_image, Pick.gramSchmidt_suffix, embed_gs]

theorem squares_image (k : ℕ) :
    squares (image A k) = Pick.suffixData (squares A) k := by
  funext j
  simp only [squares, gs_image, Pick.suffixData]

theorem squares_pos (hA : LinearIndependent ℚ A.col) (i : Fin m) : 0 < squares A i := by
  rw [squares_eq]
  exact (linearIndependent_iff_gsLengthSq_pos A).mp hA i

/-- Full column rank over the rationals, with no ambient dimension constraint. -/
theorem image_independent (hA : LinearIndependent ℚ A.col) (k : ℕ) :
    LinearIndependent ℚ (image A k).col := by
  apply (linearIndependent_iff_gsLengthSq_pos _).mpr
  intro j
  rw [← squares_eq, squares_image]
  exact squares_pos A hA (Pick.offset k j)

/-- The rational matrix has exactly as many independent columns as remain. -/
theorem image_rank (hA : LinearIndependent ℚ A.col) (k : ℕ) :
    (image A k).rank = m - k := by
  rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card (image_independent A hA k),
    Fintype.card_fin]

theorem groupOf_lattice : (groupOf A : Set (Ambient p)) = lattice (columnMap A) := by
  rw [← latticeGroup_eq, Shear.coe_latticeGroup]

/-- Identify the subgroup used in the chart, as a subgroup in the same ambient space. -/
theorem latticeGroup_image (k : ℕ) :
    Shear.latticeGroup (columnMap (image A k)) =
      projectedGroup (Shear.latticeGroup (columnMap A)) (flag (columnMap A) k) := by
  apply SetLike.coe_injective
  rw [Shear.coe_latticeGroup, columnMap_image]
  exact (Next.lattice_suffix _ _ (Shear.coe_latticeGroup _) k).symm

/-- The lattice of actual rational matrix points is exactly the orthogonal image. -/
theorem groupOf_image (k : ℕ) :
    groupOf (image A k) = projectedGroup (groupOf A) (flag (columnMap A) k) := by
  rw [← latticeGroup_eq, ← latticeGroup_eq, latticeGroup_image]

theorem image_twoHKZ (hA : LinearIndependent ℚ A.col)
    (h : TwoHKZ (groupOf A) (columnMap A)) (k : ℕ) :
    TwoHKZ (groupOf (image A k)) (columnMap (image A k)) := by
  rw [groupOf_image, columnMap_image]
  exact Next.suffix_twoHKZ _ _ (columnMap_injective A hA) h k

#print axioms squares
#print axioms image
#print axioms col_image
#print axioms embed_target
#print axioms columnMap_image
#print axioms embed_gs
#print axioms squares_eq
#print axioms cast_squares
#print axioms gs_image
#print axioms squares_image
#print axioms squares_pos
#print axioms image_independent
#print axioms image_rank
#print axioms groupOf_lattice
#print axioms latticeGroup_image
#print axioms groupOf_image
#print axioms image_twoHKZ

end CVPRelease.Projector
