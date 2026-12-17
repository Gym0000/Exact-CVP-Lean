module

public import CvprLinfty.Lattice.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section


/-!
# The actual grid modulo a rational column lattice

The quotient is formed inside `grid n δ`; it is not an abstract finite type
with an assumed cardinality. The relative-index determinant theorem supplies
the cardinality and, in particular, proves finiteness.
-/

noncomputable section

namespace CvprLinfty.Grid

variable {n : ℕ}

/-- The ideal uniform reference distribution on an arbitrary nonempty finite type. -/
def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ENNReal)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

@[simp] theorem uniformPMF_apply (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    uniformPMF α a = (Fintype.card α : ENNReal)⁻¹ := rfl

theorem uniformPMF_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (e : α ≃ β) :
    (uniformPMF α).map e = uniformPMF β := by
  classical
  ext b
  simp only [PMF.map_apply, uniformPMF_apply, tsum_fintype]
  rw [e.sum_comp (fun b' => if b = b' then (Fintype.card α : ENNReal)⁻¹ else 0)]
  simp [Fintype.card_congr e]

end CvprLinfty.Grid
