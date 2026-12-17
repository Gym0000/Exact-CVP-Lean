module

public import GDD.Lattice.Dual
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
# Rational-coordinate translation for Euclidean transference

The first and last minima are expressed using the Euclidean norm on the points
of an integer submodule. On a nonsingular rational column basis the two
minima agree with the coordinate formulas used by the linfty Ban93 proof.
Rational base change preserves the inverse-transpose dual and the independence
of the vectors used to define the last minimum.
-/

public section

namespace GDD.Lattice

open scoped Matrix

variable {n : ℕ}

/-- The first minimum is the infimum of lengths of nonzero lattice vectors. -/
@[expose] noncomputable def firstMinimum (L : Submodule ℤ (E n)) : ℝ :=
  sInf {r : ℝ | ∃ v ∈ L, v ≠ 0 ∧ r = ‖v‖}

/-- The first minimum as the infimum of nonzero vector lengths. -/
theorem firstMinimum_eq_sInf (L : Submodule ℤ (E n)) :
    firstMinimum L = sInf {r : ℝ | ∃ v ∈ L, v ≠ 0 ∧ r = ‖v‖} := by
  unfold firstMinimum
  rfl

/-- The last minimum uses the least radius containing a full independent family. -/
noncomputable def lastMinimum (L : Submodule ℤ (E n)) : ℝ :=
  sInf {r : ℝ | ∃ v : Fin n → E n,
    (∀ j, v j ∈ L) ∧ LinearIndependent ℝ v ∧ ∀ j, ‖v j‖ ≤ r}

namespace Basis

lemma rat_dual_det_ne_zero {A : Matrix (Fin n) (Fin n) ℚ} (hA : A.det ≠ 0) :
    ((A⁻¹)ᵀ).det ≠ 0 := by
  simp [Matrix.det_nonsing_inv, hA]

/-- The real embedding of the rational dual basis equals the dual of the real embedding. -/
theorem ofRat_dual (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0) :
    (ofRat A hA).dual = ofRat (A⁻¹)ᵀ (rat_dual_det_ne_zero hA) := by
  have hmul : (Rat.castHom ℝ).mapMatrix A⁻¹ * (Rat.castHom ℝ).mapMatrix A = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), map_one]
  have hinv : (A.map (Rat.castHom ℝ))⁻¹ = (A⁻¹).map (Rat.castHom ℝ) :=
    Matrix.inv_eq_left_inv hmul
  apply Basis.ext
  rw [dual_mat, ofRat_mat, ofRat_mat, hinv, Matrix.transpose_map]

end Basis

private def castVector (v : Fin n → ℚ) : E n := WithLp.toLp 2 fun i ↦ (v i : ℝ)

private lemma castVector_injective : Function.Injective (castVector (n := n)) := by
  intro v w h
  funext i
  exact Rat.cast_injective (congrArg (fun x : E n ↦ x i) h)

@[simp] private lemma castVector_zero : castVector (0 : Fin n → ℚ) = 0 := by
  ext i
  simp [castVector]

private lemma castVector_norm (v : Fin n → ℚ) :
    ‖castVector v‖ = Real.sqrt (↑(∑ i, v i ^ 2 : ℚ) : ℝ) := by
  calc
    _ = Real.sqrt (‖castVector v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = _ := by
      rw [EuclideanSpace.real_norm_sq_eq, Rat.cast_sum]
      simp [castVector]

private lemma castVector_linearIndependent {v : Fin n → Fin n → ℚ} :
    LinearIndependent ℝ (fun j ↦ castVector (v j)) ↔ LinearIndependent ℚ v := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  change LinearIndependent ℝ (e.toLinearMap ∘ (fun j i ↦ (v j i : ℝ))) ↔ _
  rw [e.toLinearMap.linearIndependent_iff_of_injOn e.injective.injOn]
  exact linearIndependent_algebraMap_comp_iff (R := ℚ) (S := ℝ) (v := v)

private lemma point_ofRat_eq_castVector (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0)
    (z : Fin n → ℤ) :
    (Basis.ofRat A hA).point z = castVector (A *ᵥ fun i ↦ (z i : ℚ)) := by
  ext i
  exact Basis.ofRat_point_apply A hA z i

private lemma points_ofRat_eq_image (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0) :
    ((Basis.ofRat A hA).points : Set (E n)) =
      castVector '' (Set.range fun z : Fin n → ℤ ↦ A *ᵥ fun i ↦ (z i : ℚ)) := by
  ext x
  simp only [SetLike.mem_coe, Basis.mem_points_iff, Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, (point_ofRat_eq_castVector A hA z).symm⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, point_ofRat_eq_castVector A hA z⟩

/-- The first minimum in the exact rational-coordinate form of the linfty definition. -/
theorem firstMinimum_ofRat (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0) :
    firstMinimum (Basis.ofRat A hA).points =
      sInf {r : ℝ | ∃ v ∈ Set.range (fun z : Fin n → ℤ ↦ A *ᵥ fun i ↦ (z i : ℚ)),
        v ≠ 0 ∧ r = Real.sqrt (↑(∑ i, v i ^ 2 : ℚ) : ℝ)} := by
  unfold firstMinimum
  congr 1
  ext r
  constructor
  · rintro ⟨v, hv, hne, rfl⟩
    have hv' : v ∈ ((Basis.ofRat A hA).points : Set (E n)) := hv
    rw [points_ofRat_eq_image A hA] at hv'
    obtain ⟨w, hw, rfl⟩ := hv'
    refine ⟨w, hw, ?_, castVector_norm w⟩
    intro hzero
    exact hne (by simp [hzero])
  · rintro ⟨v, hv, hne, rfl⟩
    refine ⟨castVector v, ?_, ?_, (castVector_norm v).symm⟩
    · change castVector v ∈ ((Basis.ofRat A hA).points : Set (E n))
      rw [points_ofRat_eq_image A hA]
      exact ⟨v, hv, rfl⟩
    · intro hzero
      exact hne (castVector_injective (hzero.trans castVector_zero.symm))

/-- The last minimum in the exact rational-coordinate form of the linfty definition. -/
theorem lastMinimum_ofRat (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0) :
    lastMinimum (Basis.ofRat A hA).points =
      sInf {r : ℝ | ∃ v : Fin n → Fin n → ℚ,
        (∀ j, v j ∈ Set.range (fun z : Fin n → ℤ ↦ A *ᵥ fun i ↦ (z i : ℚ))) ∧
        LinearIndependent ℚ v ∧ ∀ j, Real.sqrt (↑(∑ i, v j i ^ 2 : ℚ) : ℝ) ≤ r} := by
  unfold lastMinimum
  congr 1
  ext r
  constructor
  · rintro ⟨v, hv, hind, hnorm⟩
    have hv' (j : Fin n) : v j ∈ ((Basis.ofRat A hA).points : Set (E n)) := hv j
    simp_rw [points_ofRat_eq_image A hA, Set.mem_image] at hv'
    choose w hw hwv using hv'
    have heq : (fun j ↦ castVector (w j)) = v := funext hwv
    refine ⟨w, hw, castVector_linearIndependent.mp (heq.symm ▸ hind), fun j ↦ ?_⟩
    rw [← castVector_norm, hwv]
    exact hnorm j
  · rintro ⟨v, hv, hind, hnorm⟩
    refine ⟨fun j ↦ castVector (v j), ?_, castVector_linearIndependent.mpr hind, fun j ↦ ?_⟩
    · intro j
      change castVector (v j) ∈ ((Basis.ofRat A hA).points : Set (E n))
      rw [points_ofRat_eq_image A hA]
      exact ⟨v j, hv j, rfl⟩
    · rw [castVector_norm]
      exact hnorm j

/-- Ban93 (2.1) at index `n`, on nonsingular rational inputs in the Euclidean representation. -/
def EuclideanTransference : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), 1 ≤ n → ∀ hA : A.det ≠ 0,
    lastMinimum (Basis.ofRat A hA).points * firstMinimum (dual (Basis.ofRat A hA).points) ≤ (n : ℝ)

/-- Translation of the Ban93 proposition between the Euclidean and rational-coordinate forms. -/
theorem euclideanTransference_iff_coordinates :
    EuclideanTransference ↔
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), 1 ≤ n → A.det ≠ 0 →
        sInf {r : ℝ | ∃ v : Fin n → Fin n → ℚ,
          (∀ j, v j ∈ Set.range (fun z : Fin n → ℤ ↦ A *ᵥ fun i ↦ (z i : ℚ))) ∧
          LinearIndependent ℚ v ∧ ∀ j, Real.sqrt (↑(∑ i, v j i ^ 2 : ℚ) : ℝ) ≤ r} *
        sInf {r : ℝ | ∃ v ∈ Set.range (fun z : Fin n → ℤ ↦ (A⁻¹)ᵀ *ᵥ fun i ↦ (z i : ℚ)),
          v ≠ 0 ∧ r = Real.sqrt (↑(∑ i, v i ^ 2 : ℚ) : ℝ)} ≤ (n : ℝ) := by
  unfold EuclideanTransference
  simp only [← Basis.dual_points, Basis.ofRat_dual, lastMinimum_ofRat, firstMinimum_ofRat]

end GDD.Lattice

namespace GDD.Lattice

/-- The last minimum as the infimum of radii of full independent lattice families. -/
theorem lastMinimum_eq_sInf {n : ℕ} (L : Submodule ℤ (E n)) :
    lastMinimum L = sInf {r : ℝ | ∃ v : Fin n → E n,
      (∀ j, v j ∈ L) ∧ LinearIndependent ℝ v ∧ ∀ j, ‖v j‖ ≤ r} := by
  unfold lastMinimum
  rfl

end GDD.Lattice
