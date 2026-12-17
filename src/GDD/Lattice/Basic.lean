module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Full-rank Euclidean lattices

The ambient space `E n` is `EuclideanSpace ℝ (Fin n)`, with the ℓ² norm and real
inner product. A `Basis n` stores a real square matrix `mat` with nonzero determinant.
Its columns form a real basis, and `B.points` is the integer span of these columns.
`B.point z` has coordinates `B.mat *ᵥ (fun i ↦ (z i : ℝ))`. The equivalence `B.coords`
indexes each lattice point once and `B.points` carries Mathlib's lattice instances.

`B.covolume` is `|B.mat.det|`, and `covolume_points` identifies it with the
Lebesgue covolume. `translate B.points a` represents `Bℤⁿ + a` as a set, with
`translateEquiv` giving the reindexing by `B.points`. `GDD.Lattice.Dual` identifies the
integer-pairing dual of `B.points` with the lattice of `(B.mat⁻¹)ᵀ`.

For the paper's nonsingular rational input `A`, use `Basis.ofRat A hA`. It casts matrix
entries to `ℝ`. The cast preserves the determinant and sends the rational product `A z`
to `(Basis.ofRat A hA).point z` with the same integer coefficient vector `z`.
-/

public section

namespace GDD.Lattice

open MeasureTheory
open scoped Matrix

/-- Ambient Euclidean space with the ℓ² norm. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- A full-rank column basis for a lattice in `E n`. -/
@[ext] structure Basis (n : ℕ) where
  mat : Matrix (Fin n) (Fin n) ℝ
  det_ne_zero : mat.det ≠ 0

namespace Basis

/-- Multiplication by the basis matrix as a Euclidean linear equivalence. -/
noncomputable def linearEquiv (B : Basis n) : E n ≃ₗ[ℝ] E n :=
  B.mat.toLinearEquiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (isUnit_iff_ne_zero.mpr B.det_ne_zero)

lemma linearEquiv_apply (B : Basis n) (x : E n) :
    B.linearEquiv x = B.mat.toEuclideanLin x := by
  unfold linearEquiv
  rfl

/-- The real basis whose vectors are the columns of `B.mat`. -/
noncomputable def realBasis (B : Basis n) : Module.Basis (Fin n) ℝ (E n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map B.linearEquiv

lemma realBasis_apply (B : Basis n) (i : Fin n) :
    B.realBasis i = B.mat.toEuclideanLin (EuclideanSpace.single i 1) := by
  rw [realBasis, Module.Basis.map_apply, linearEquiv_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply]

/-- The lattice as an integer submodule of Euclidean space. -/
noncomputable def points (B : Basis n) : Submodule ℤ (E n) :=
  Submodule.span ℤ (Set.range B.realBasis)

lemma points_eq_span (B : Basis n) :
    B.points = Submodule.span ℤ (Set.range B.realBasis) := by
  unfold points
  rfl

instance (B : Basis n) : DiscreteTopology B.points := by
  rw [points_eq_span]
  infer_instance

instance (B : Basis n) : IsZLattice ℝ B.points := by
  constructor
  rw [points_eq_span]
  exact IsZLattice.span_top

/-- The same column basis, viewed over `ℤ` in the lattice. -/
noncomputable def intBasis (B : Basis n) : Module.Basis (Fin n) ℤ B.points :=
  B.realBasis.restrictScalars ℤ

@[simp] lemma coe_intBasis (B : Basis n) (i : Fin n) :
    (B.intBasis i : E n) = B.realBasis i :=
  Module.Basis.restrictScalars_apply ℤ B.realBasis i

/-- Integer coefficient vectors index lattice points bijectively. -/
noncomputable def coords (B : Basis n) : (Fin n → ℤ) ≃ B.points :=
  B.intBasis.equivFun.symm.toEquiv

/-- The point `Bz` of the lattice, for integer coefficients `z`. -/
noncomputable def point (B : Basis n) (z : Fin n → ℤ) : E n := B.coords z

@[simp] lemma coe_coords (B : Basis n) (z : Fin n → ℤ) :
    (B.coords z : E n) = B.point z := by
  unfold point
  rfl

lemma point_eq_sum (B : Basis n) (z : Fin n → ℤ) :
    B.point z = ∑ i, z i • B.realBasis i := by
  change ((B.intBasis.equivFun.symm z : B.points) : E n) = _
  simp [Module.Basis.equivFun_symm_apply]

lemma point_apply (B : Basis n) (z : Fin n → ℤ) (i : Fin n) :
    B.point z i = (B.mat *ᵥ fun j ↦ (z j : ℝ)) i := by
  rw [point_eq_sum]
  change (∑ j, z j • B.realBasis j) i = _
  simp [realBasis_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

lemma point_mem (B : Basis n) (z : Fin n → ℤ) : B.point z ∈ B.points := (B.coords z).2

lemma point_injective (B : Basis n) : Function.Injective B.point :=
  Subtype.coe_injective.comp B.coords.injective

lemma mem_points_iff (B : Basis n) {x : E n} : x ∈ B.points ↔ ∃ z, B.point z = x :=
  ⟨fun hx ↦ ⟨B.coords.symm ⟨x, hx⟩, congrArg Subtype.val (B.coords.apply_symm_apply ⟨x, hx⟩)⟩,
    fun ⟨z, hz⟩ ↦ hz ▸ B.point_mem z⟩

@[simp] lemma point_zero (B : Basis n) : B.point 0 = 0 := by
  rw [point_eq_sum]
  simp

/-- The positive covolume of the column lattice. -/
noncomputable def covolume (B : Basis n) : ℝ := |B.mat.det|

lemma covolume_eq_abs_det (B : Basis n) : B.covolume = |B.mat.det| := by
  unfold covolume
  rfl

lemma covolume_pos (B : Basis n) : 0 < B.covolume := abs_pos.mpr B.det_ne_zero

lemma covolume_points (B : Basis n) : ZLattice.covolume B.points = B.covolume := by
  let b₀ := EuclideanSpace.basisFun (Fin n) ℝ
  rw [ZLattice.covolume_eq_det_mul_measureReal B.points volume B.intBasis b₀.toBasis]
  have hvol : volume.real (ZSpan.fundamentalDomain b₀.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped b₀.toBasis volume)]
    change (volume (parallelepiped b₀)).toReal = 1
    rw [b₀.volume_parallelepiped, ENNReal.toReal_one]
  rw [hvol, mul_one, covolume, Module.Basis.det_apply]
  congr 2
  ext i j
  simp [Module.Basis.toMatrix_apply, realBasis_apply, Matrix.toLpLin_apply, b₀]

/-- Entrywise real embedding of a nonsingular rational input basis. -/
noncomputable def ofRat (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0) : Basis n where
  mat := (Rat.castHom ℝ).mapMatrix A
  det_ne_zero := by
    rw [← (Rat.castHom ℝ).map_det]
    intro h
    apply hA
    exact Rat.cast_injective (h.trans (map_zero (Rat.castHom ℝ)).symm)

@[simp] lemma ofRat_mat (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0) :
    (ofRat A hA).mat = A.map (Rat.castHom ℝ) := by
  unfold ofRat
  rfl

@[simp] lemma ofRat_point_apply (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0)
    (z : Fin n → ℤ) (i : Fin n) :
    (ofRat A hA).point z i = ((A *ᵥ fun j ↦ (z j : ℚ)) i : ℝ) := by
  rw [point_apply, ofRat_mat]
  simp [Matrix.mulVec, dotProduct]

end Basis

/-- Translate of an integer submodule by `a`. -/
def translate (L : Submodule ℤ (E n)) (a : E n) : Set (E n) := {x | x - a ∈ L}

lemma mem_translate_iff {L : Submodule ℤ (E n)} {a x : E n} :
    x ∈ translate L a ↔ x - a ∈ L := by
  unfold translate
  rfl

/-- Reindex the translated lattice by the original lattice points. -/
def translateEquiv (L : Submodule ℤ (E n)) (a : E n) : L ≃ translate L a where
  toFun x := ⟨a + x, by simp [translate, add_comm a]⟩
  invFun x := ⟨x - a, x.2⟩
  left_inv x := Subtype.ext (by simp [add_comm a])
  right_inv x := Subtype.ext (by simp [add_comm a])

@[simp] lemma coe_translateEquiv (L : Submodule ℤ (E n)) (a : E n) (x : L) :
    (translateEquiv L a x : E n) = a + x := by
  unfold translateEquiv
  rfl

end GDD.Lattice
