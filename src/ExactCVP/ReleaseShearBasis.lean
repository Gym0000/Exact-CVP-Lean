import ExactCVP.ReleaseShearCoefficients
import ExactCVP.ReleaseShearLattice

/-!
# Integral bases of the level and its ambient realization

The coefficient equivalence is multiplication by the concrete matrix.
Transporting the standard integer basis along this equivalence gives the
columns of the matrix, including in rank zero.
-/

noncomputable section
namespace CVPRelease.Shear

open CVP.BinaryFiber CVP.CircleKeys CVP.FlagBasis
open scoped Matrix

variable {d m : ℕ} (M : Maps (15*d) m) (j : ℕ)

/-- The coordinate isomorphism onto the actual level as a ℤ-module. -/
def levelEquiv : (Fin (15*d+m) → ℤ) ≃ₗ[ℤ] (level (e d m) M j).toIntSubmodule := by
  let f := (T M j).mulVecLin.codRestrict (level (e d m) M j).toIntSubmodule
    (fun z => (mem_level_iff M j _).mpr ⟨z, rfl⟩)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · exact fun _ _ h => mulVec_injective M j (congrArg Subtype.val h)
  · intro x
    obtain ⟨z, hz⟩ := (mem_level_iff M j x.val).mp x.property
    exact ⟨z, Subtype.ext hz⟩

theorem levelEquiv_apply (z : Fin (15*d+m) → ℤ) :
    (levelEquiv M j z).val = T M j *ᵥ z := rfl

theorem levelEquiv_eq_applyT (z : Fin (15*d+m) → ℤ) :
    (levelEquiv M j z).val = applyT M j z := (applyT_eq M j z).symm

/-- The integer basis of the key kernel. -/
def levelBasis : Module.Basis (Fin (15*d+m)) ℤ (level (e d m) M j).toIntSubmodule :=
  (Pi.basisFun ℤ _).map (levelEquiv M j)

theorem levelBasis_apply (i : Fin (15*d+m)) :
    (levelBasis M j i).val = (T M j).col i := by
  rw [levelBasis, Module.Basis.map_apply, Pi.basisFun_apply, levelEquiv_apply,
    Matrix.mulVec_single_one]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : (Fin (15*d+m) → ℝ) →ₗ[ℝ] E)

theorem evalInt_levelBasis (i : Fin (15*d+m)) :
    evalInt B (levelBasis M j i).val = column (transform B (T M j)) i := by
  rw [levelBasis_apply, column, transform, LinearMap.comp_apply,
    Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rfl

/-- Transport the standard integer basis into the ambient level lattice. -/
def ambientBasis (hB : Function.Injective B) :
    Module.Basis (Fin (15*d+m)) ℤ (latticeGroup (transform B (T M j))) :=
  (Pi.basisFun ℤ _).map (coords _ (transform_T_injective B M j hB)).symm.toIntLinearEquiv

theorem ambientBasis_apply (hB : Function.Injective B) (i : Fin (15*d+m)) :
    (ambientBasis M j B hB i : E) = column (transform B (T M j)) i := by
  rw [ambientBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change transform B (T M j) (fun r => ((Pi.single i 1 : Fin (15*d+m) → ℤ) r : ℝ)) = _
  rw [column]
  refine congrArg _ (funext fun r => ?_)
  simp [Pi.single_apply, apply_ite]

theorem relIndex_transform (hB : Function.Injective B) :
    (latticeGroup (transform B (T M j))).relIndex (latticeGroup B) = 2^(blocks j * d) := by
  rw [latticeGroup_transform]
  have h := AddSubgroup.relIndex_map_map_of_injective (level (e d m) M j) ⊤
    (evalInt_injective B hB)
  rw [AddSubgroup.map_top, AddSubgroup.relIndex_top_right, index_level] at h
  exact h

end CVPRelease.Shear
