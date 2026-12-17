import ExactCVP.ReleaseTwiceCoeff

/-!
# Geometry of the two lists

The point, residual, lattice subgroup and half-pair operations are the ones
used by the list and recombination theorems. Column independence is needed
only to read coefficient parity back from a quotient-group equality.
-/

namespace CVPRelease.Twice

open Spec CVP.FixedMoves CVP.ListCard
open CVP.Recombination (mid diff tag)

noncomputable section

variable {m n : ℕ} (B : Basis m n) (s : Fin m → ℚ) (h : Coeff n)

/-- Both translates use the same positive half-shift. -/
def X (a : Coeff n) : Ambient m := residual B s a + (1/2 : ℝ) • point B h

def Y (b : Coeff n) : Ambient m := residual B s b + (1/2 : ℝ) • point B h

def W (a a' : Coeff n) := mid (X B s h a) (X B s h a')

def Z (c c' : Coeff n) := diff (X B s h c) (X B s h c')

def V (b : Coeff n) := Y B s h b

theorem point_add (a b : Coeff n) :
    point B (a + b) = point B a + point B b := by
  rw [← sub_neg_eq_add, point_sub, point_neg, sub_neg_eq_add]

theorem W_eq (a a' : Coeff n) :
    W B s h a a' = (1/2 : ℝ) • point B (a + a' + h) -
      WithLp.toLp 2 (fun i => (s i : ℝ)) := by
  rw [point_add, point_add]
  unfold W mid X CVP.FixedMoves.residual
  module

theorem Z_eq (c c' : Coeff n) :
    Z B s h c c' = (1/2 : ℝ) • point B (c - c') := by
  rw [point_sub]
  unfold Z diff X CVP.FixedMoves.residual
  module

theorem V_eq (b : Coeff n) :
    V B s h b = (1/2 : ℝ) • point B (b + b + h) -
      WithLp.toLp 2 (fun i => (s i : ℝ)) := by
  rw [point_add, point_add]
  unfold V Y CVP.FixedMoves.residual
  module

variable {a a' c c' : Coeff n} {t t₁ t₂ : Fin m → ℚ}

/-- Recover the original residual for every compatible cross-pair.
This geometric identity holds for any additive splitting of the target. -/
theorem recombine (sum : t₁ + t₂ = t) (e : label a a' = label c c') (b : Coeff n) :
    W B t₁ h a a' + Z B t₁ h c c' + V B t₂ h b =
      residual B t (recover h a a' c c' b) := by
  let r := recover h a a' c c' b
  have coeff : a + a' + h + (c - c') + (b + b + h) = r + r := by
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, r]
    have := twice_recover e h b j
    omega
  have pt := congrArg (point B) coeff
  rw [point_add, point_add, point_add B r] at pt
  have targets : WithLp.toLp 2 (fun i => (t i : ℝ)) =
      (WithLp.toLp 2 (fun i => (t₁ i : ℝ)) + WithLp.toLp 2 (fun i => (t₂ i : ℝ)) :
        Ambient m) := by
    subst t
    apply PiLp.ext
    intro i
    simp
  rw [W_eq, Z_eq, V_eq, CVP.FixedMoves.residual, targets]
  change _ = point B r - _
  calc
    _ = (1/2 : ℝ) • (point B (a + a' + h) + point B (c - c') + point B (b + b + h)) -
        (WithLp.toLp 2 (fun i => (t₁ i : ℝ)) + WithLp.toLp 2 (fun i => (t₂ i : ℝ))) := by
      module
    _ = _ := by rw [pt]; module

theorem norm_recombine (sum : t₁ + t₂ = t) (e : label a a' = label c c') (b : Coeff n) :
    ‖W B t₁ h a a' + Z B t₁ h c c' + V B t₂ h b‖ ^ 2 =
      (CVPBase.Distance.squared B t (recover h a a' c c' b) : ℝ) := by
  rw [recombine B h sum e, norm_residual_sq]

/-- Difference of the two geometric representatives of the labels. -/
theorem Z_sub_Z (a a' c c' : Coeff n) :
    Z B s h a a' - Z B s h c c' =
      (1/2 : ℝ) • point B ((a - a') - (c - c')) := by
  rw [Z_eq, Z_eq, point_sub B (a - a'), smul_sub]

theorem tag_eq_of_label (e : label a a' = label c c') :
    tag (groupOf B) (X B s h a) (X B s h a') =
      tag (groupOf B) (X B s h c) (X B s h c') := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change Z B s h a a' - Z B s h c c' ∈ lattice B
  let u : Coeff n := fun j => (a j - a' j - (c j - c' j)) / 2
  have eq : (a - a') - (c - c') = u + u := by
    funext j
    have hj := congrFun e j
    simp only [label] at hj
    simp only [u, Pi.sub_apply, Pi.add_apply]
    omega
  refine ⟨u, ?_⟩
  rw [Z_sub_Z, eq, point_add]
  module

/-- For an independent basis, equality in the geometric quotient is
exactly the executable equality of the digits of the two differences. -/
theorem tag_eq_iff_label (ind : LinearIndependent ℚ B.col) :
    tag (groupOf B) (X B s h a) (X B s h a') =
      tag (groupOf B) (X B s h c) (X B s h c') ↔ label a a' = label c c' := by
  refine ⟨fun he => ?_, tag_eq_of_label B s h⟩
  have mem : Z B s h a a' - Z B s h c c' ∈ lattice B :=
    QuotientAddGroup.eq_iff_sub_mem.mp he
  obtain ⟨u, hu⟩ := mem
  rw [Z_sub_Z] at hu
  have eq : u + u = (a - a') - (c - c') := by
    apply residual_injective B s ind
    rw [CVP.FixedMoves.residual, CVP.FixedMoves.residual, point_add, hu]
    module
  funext j
  have hj := congrFun eq j
  simp only [Pi.add_apply, Pi.sub_apply] at hj
  unfold label
  omega

#print axioms recombine
#print axioms norm_recombine
#print axioms tag_eq_of_label
#print axioms tag_eq_iff_label

end
end CVPRelease.Twice
