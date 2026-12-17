import ExactCVP.ReleaseActualTagsTransport
import CVP.SplitLabels

/-!
# Light labels at the actual list inputs

The geometric assertions below need no rank assumption. In particular, both
lists may use their own size budgets. The minimizer is fixed before the tape
and the two lists are chosen.
-/

noncomputable section
namespace CVPRelease.ActualTags

open Spec CVP CVP.ListCard CVP.FixedMoves CVP.ParityMass CVP.ParityMass.Discrete
open CVP.Parameters CVP.SameCode

variable {p n : ℕ} (B : Basis p n) (t : Fin p → ℚ)
    {m : groupOf B} {w : Fin n → Bool} {H tHot : ℝ}

/-- Membership in the intrinsic light set includes both mass tests at exactly
the two shifted input targets. This implication does not need minimality. -/
theorem light_ratios
    (hw : toTag B w ∈ light (groupOf B) (origin t) m (2 * H) tHot (threshold n)) :
    ratio (groupOf B) (origin (Twice.shifted B t (bitLift w))) tHot ≤ threshold n ∧
    ratio (groupOf B) (origin (Twice.shifted B 0 (bitLift w))) tHot ≤ threshold n := by
  classical
  rw [(shifted_transport B t w).mass, (zero_transport B w).mass]
  exact (Finset.mem_filter.mp hw).2

/-- The rounded thresholds in the two list budgets also suffice. -/
theorem light_table_bounds
    (hw : toTag B w ∈ light (groupOf B) (origin t) m (2 * H) tHot (threshold n)) :
    ratio (groupOf B) (origin (Twice.shifted B t (bitLift w))) tHot ≤ (2 : ℝ) ^ table n ∧
    ratio (groupOf B) (origin (Twice.shifted B 0 (bitLift w))) tHot ≤ (2 : ℝ) ^ table n := by
  have bound : threshold n ≤ (2 : ℝ) ^ table n := by
    rw [← Real.rpow_natCast]
    exact expTwo_le (table_round n).1
  obtain ⟨h₁, h₂⟩ := light_ratios B t hw
  exact ⟨h₁.trans bound, h₂.trans bound⟩

variable {δ : ℚ} {d₁ a₁ d₂ a₂ : ℕ} {xs ys : List (Coeff n)}

/-- The signed bounds and the prescribed sum hold in either order on the
actual residual finsets. No translation of either finset is performed. -/
theorem split_endpoints
    (hm : ‖origin t + (m : Ambient p)‖ ^ 2 = offset (groupOf B) (origin t))
    (hw : toTag B w ∈ light (groupOf B) (origin t) m (2 * (δ : ℝ)) tHot (threshold n))
    (gx : Lists.Good B (Twice.shifted B t (bitLift w)) δ d₁ a₁ xs)
    (gy : Lists.Good B (Twice.shifted B 0 (bitLift w)) δ d₂ a₂ ys) :
    let U := residuals B (Twice.shifted B t (bitLift w)) xs
    let V := residuals B (Twice.shifted B 0 (bitLift w)) ys
    (∃ u ∈ U, ∃ v ∈ V, u + v = origin t + m) ∧
    (∃ v ∈ V, ∃ u ∈ U, v + u = origin t + m) ∧
    Endpoints (groupOf B) U V (offset (groupOf B) (origin t)) (3 * (δ : ℝ)) ∧
    Endpoints (groupOf B) V U (offset (groupOf B) (origin t)) (3 * (δ : ℝ)) := by
  intro U V
  obtain ⟨_, _, _, tx, nx, cx, _⟩ := gx
  obtain ⟨_, _, _, ty, ny, cy, _⟩ := gy
  have A := shifted_transport B t w
  have Z := zero_transport B w
  obtain ⟨hit, endpoints⟩ := Recombination.split_endpoints (groupOf B) hm hw
    ((A.parity U).mp tx) ((Z.parity V).mp ty)
    ((A.near _ U).mp nx) ((Z.near _ V).mp ny) cx cy
  refine ⟨hit, ?_, endpoints⟩
  obtain ⟨u, hu, v, hv, eq⟩ := hit
  exact ⟨v, hv, u, hu, (add_comm v u).trans eq⟩

/-- Compare in the rational squared-distance order, preserving ties. -/
theorem nearest_iff_minimum (z : Coeff n) :
    Nearest B t z ↔ ‖origin t + point B z‖ ^ 2 = offset (groupOf B) (origin t) := by
  constructor
  · intro hz
    refine (offset_eq (groupOf B) (origin t) ⟨point B z, z, rfl⟩ ?_).symm
    intro k
    obtain ⟨y, hy⟩ := k.property
    change ‖origin t + point B z‖ ^ 2 ≤ ‖origin t + (k : Ambient p)‖ ^ 2
    rw [← hy, translate, translate, norm_residual_sq, norm_residual_sq]
    exact_mod_cast hz y
  · intro hz y
    have le := hz.trans_le (offset_le (groupOf B) (origin t) ⟨point B y, y, rfl⟩)
    change ‖origin t + point B z‖ ^ 2 ≤ ‖origin t + point B y‖ ^ 2 at le
    rw [translate, translate, norm_residual_sq, norm_residual_sq] at le
    exact_mod_cast le

/-- One pair of original list entries realizes the specified lattice element
in both orders. The integer correction is the very same bit lift. -/
theorem nearest_pair
    (hm : ‖origin t + (m : Ambient p)‖ ^ 2 = offset (groupOf B) (origin t))
    (hw : toTag B w ∈ light (groupOf B) (origin t) m (2 * (δ : ℝ)) tHot (threshold n))
    (gx : Lists.Good B (Twice.shifted B t (bitLift w)) δ d₁ a₁ xs)
    (gy : Lists.Good B (Twice.shifted B 0 (bitLift w)) δ d₂ a₂ ys) :
    ∃ a ∈ xs, ∃ b ∈ ys,
      point B (a + b + bitLift w) = (m : Ambient p) ∧ Nearest B t (a + b + bitLift w) ∧
      point B (b + a + bitLift w) = (m : Ambient p) ∧ Nearest B t (b + a + bitLift w) := by
  obtain ⟨u, hu, v, hv, eq⟩ := (split_endpoints B t hm hw gx gy).1
  obtain ⟨a, ha, rfl⟩ := mem_residuals.mp hu
  obtain ⟨b, hb, rfl⟩ := mem_residuals.mp hv
  rw [add_shifted, ← translate] at eq
  have pt := add_left_cancel eq
  have near := (nearest_iff_minimum B t (a + b + bitLift w)).mpr (by rw [pt, hm])
  refine ⟨a, ha, b, hb, pt, near, ?_⟩
  rw [add_comm b a]
  exact ⟨pt, near⟩

/-- For independent columns the output sum recovers the actual designated
nearest coefficient, including when the nearest point is not unique. -/
theorem fixed_coefficient (ind : LinearIndependent ℚ B.col)
    {z : Coeff n} (hz : Nearest B t z)
    (hw : toTag B w ∈ light (groupOf B) (origin t) ⟨point B z, z, rfl⟩
      (2 * (δ : ℝ)) tHot (threshold n))
    (gx : Lists.Good B (Twice.shifted B t (bitLift w)) δ d₁ a₁ xs)
    (gy : Lists.Good B (Twice.shifted B 0 (bitLift w)) δ d₂ a₂ ys) :
    ∃ a ∈ xs, ∃ b ∈ ys, a + b + bitLift w = z ∧ b + a + bitLift w = z := by
  obtain ⟨a, ha, b, hb, pt, _⟩ :=
    nearest_pair B t (m := ⟨point B z, z, rfl⟩) ((nearest_iff_minimum B t z).mp hz) hw gx gy
  have eq : a + b + bitLift w = z := by
    apply residual_injective B t ind
    rw [← translate, ← translate, pt]
  exact ⟨a, ha, b, hb, eq, by rw [add_comm b a, eq]⟩

#print axioms light_ratios
#print axioms light_table_bounds
#print axioms split_endpoints
#print axioms nearest_iff_minimum
#print axioms nearest_pair
#print axioms fixed_coefficient

end CVPRelease.ActualTags
