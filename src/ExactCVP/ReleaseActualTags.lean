import ExactCVP.ReleaseTwice
import ExactCVP.ReleaseLists
import ExactCVP.ReleaseGrid
import CVP.AdaptiveSearch
import CVP.SplitLabels
import ExactCVP.ReleaseActualTagsProbability

/-!
# Actual input-basis tags for the two-list CVP transition

* `bitLift`, `shift`, `queries` and `tolerance` compute the data for the two list calls.
* `input_representatives`, `toTag_eq_iff` and `tagEquiv` match the two transversals
  modulo twice the lattice. `fairBits_map` gives the exact pushforward law.
* `shifted_transport` preserves the minimum, mass ratio and both list predicates.
  `light_ratios`, `split_endpoints` and `nearest_pair` refer to the actual shifted targets.
* `light_probability` counts tapes mapping to the intrinsic light set.
  `actual_probability` states the guarantee using only the computed queries and the
  fixed minimizer. `grid_transition` derives the widths from the finite matrix grid.

The probability concerns the label draw. The conclusions for returned lists are
conditional on their two correctness statements, with no assumption on how the
lists are coupled. The analysis label and the minimizer are absent from the code.
-/

namespace CVPRelease.ActualTags

open Spec RationalChart CVP CVP.ListCard CVP.FixedMoves CVP.ParityMass
open CVP.ParityMass.Discrete CVP.Parameters CVP.SameCode GDD.Prob

/-- Exact squared-distance tolerance for both hot calls. -/
def tolerance (c : Schedule) (n : ℕ) (coldSq : ℚ) : ℚ :=
  Exact.mul (Exact.integer (labels c n)) coldSq

noncomputable section

variable {p n : ℕ} {c : Schedule} {coldSq hotSq : ℚ} {s tHot : ℝ} {δ : ℚ}

theorem tolerance_eq (c : Schedule) (n : ℕ) (coldSq : ℚ) :
    tolerance c n coldSq = (labels c n : ℚ) * coldSq := by
  rw [tolerance, Exact.mul_eq, Exact.integer_eq, Int.cast_natCast]

theorem tolerance_real (c : Schedule) (n : ℕ) (hc : 0 ≤ coldSq) :
    (tolerance c n coldSq : ℝ) = (labels c n : ℝ) * Real.sqrt (coldSq : ℝ) ^ 2 := by
  rw [tolerance_eq, Rat.cast_mul, Rat.cast_natCast, Real.sq_sqrt (by exact_mod_cast hc)]

/-- The same rational tolerance meets the numerical premise of both hot list calls. -/
theorem tolerance_bound (large : Large c n) (hc : 0 ≤ coldSq) (order : coldSq ≤ hotSq) :
    0 ≤ tolerance c n coldSq ∧
    (Real.pi / Real.log 2) * (tolerance c n coldSq : ℝ) ≤ (hot c n : ℝ) * (hotSq : ℝ) := by
  rw [tolerance_eq, Rat.cast_mul, Rat.cast_natCast, ← mul_assoc]
  exact ⟨by positivity, mul_le_mul large.tolerance (by exact_mod_cast order)
    (by exact_mod_cast hc) (Nat.cast_nonneg _)⟩

variable (B : Basis p n) (t : Fin p → ℚ) (m : groupOf B)

/-- Success of the label draw, stated without any intrinsic tag or representative.
Each pair of correct returns works in both target placements. -/
structure Usable (δ : ℚ) (tHot : ℝ) (w : Fin n → Bool) : Prop where
  first : ratio (groupOf B) (origin (queries B t w).1) tHot ≤ threshold n
  second : ratio (groupOf B) (origin (queries B t w).2) tHot ≤ threshold n
  endpoints : ∀ {d₁ a₁ d₂ a₂ : ℕ} {xs ys : List (Coeff n)},
    Lists.Good B (queries B t w).1 δ d₁ a₁ xs →
    Lists.Good B (queries B t w).2 δ d₂ a₂ ys →
    let U := residuals B (queries B t w).1 xs
    let V := residuals B (queries B t w).2 ys
    (∃ u ∈ U, ∃ v ∈ V, u + v = origin t + m) ∧
    (∃ v ∈ V, ∃ u ∈ U, v + u = origin t + m) ∧
    Endpoints (groupOf B) U V (offset (groupOf B) (origin t)) (3 * (δ : ℝ)) ∧
    Endpoints (groupOf B) V U (offset (groupOf B) (origin t)) (3 * (δ : ℝ))
  coefficients : ∀ {d₁ a₁ d₂ a₂ : ℕ} {xs ys : List (Coeff n)},
    Lists.Good B (queries B t w).1 δ d₁ a₁ xs →
    Lists.Good B (queries B t w).2 δ d₂ a₂ ys →
    ∃ a ∈ xs, ∃ b ∈ ys,
      point B (a + b + bitLift w) = (m : Ambient p) ∧ Nearest B t (a + b + bitLift w) ∧
      point B (b + a + bitLift w) = (m : Ambient p) ∧ Nearest B t (b + a + bitLift w)

theorem usable_of_light
    (hm : ‖origin t + (m : Ambient p)‖ ^ 2 = offset (groupOf B) (origin t))
    {w : Fin n → Bool}
    (hw : toTag B w ∈ light (groupOf B) (origin t) m (2 * (δ : ℝ)) tHot (threshold n)) :
    Usable B t m δ tHot w := by
  obtain ⟨h₁, h₂⟩ := light_ratios B t hw
  constructor
  · rw [queries_eq]
    exact h₁
  · rw [queries_eq]
    exact h₂
  · intro d₁ a₁ d₂ a₂ xs ys
    rw [queries_eq]
    exact split_endpoints B t hm hw
  · intro d₁ a₁ d₂ a₂ xs ys
    rw [queries_eq]
    exact nearest_pair B t hm hw

/-- A single independent n-bit tape makes both computed targets usable.
The two ratios are unconditional on the lists, and the fixed-sum conclusions
apply simultaneously to every pair of correct returns. -/
theorem actual_probability (ind : LinearIndependent ℚ B.col) (large : Large c n)
    (hm : ‖origin t + (m : Ambient p)‖ ^ 2 = offset (groupOf B) (origin t))
    (hs : 0 < s) (ht : 0 < tHot)
    (dense : (2 : ℝ) ^ (n - labels c n) < ratio (groupOf B) (origin t) s)
    (allowance : (labels c n : ℝ) * s ^ 2 ≤ (δ : ℝ)) :
    1 / (4 * (2 : ℝ) ^ labels c n) ≤
      eventProb (Draw.fairBits n) {w | Usable B t m δ tHot w} := by
  refine (light_probability B t m ind large hs ht dense allowance).trans (eventProb_mono _ ?_)
  exact fun _ hw => usable_of_light B t m hm hw

/-- Specialization to rational squared widths, using the exact schedule tolerance. -/
theorem actual_probability_squared (ind : LinearIndependent ℚ B.col) (large : Large c n)
    (hm : ‖origin t + (m : Ambient p)‖ ^ 2 = offset (groupOf B) (origin t))
    (hc : 0 < coldSq) (hh : 0 < hotSq)
    (dense : (2 : ℝ) ^ (n - labels c n) <
      ratio (groupOf B) (origin t) (Real.sqrt (coldSq : ℝ))) :
    1 / (4 * (2 : ℝ) ^ labels c n) ≤ eventProb (Draw.fairBits n)
      {w | Usable B t m (tolerance c n coldSq) (Real.sqrt (hotSq : ℝ)) w} :=
  actual_probability B t m ind large hm (by positivity) (by positivity) dense
    (tolerance_real c n hc.le).symm.le

/-- The finite matrix grid contains a pair at which the direct ratio bound
holds or the two actual queries have the stated probability of success. -/
theorem grid_transition (ind : LinearIndependent ℚ B.col) (large : Large c n)
    (hm : ‖origin t + (m : Ambient p)‖ ^ 2 = offset (groupOf B) (origin t)) :
    let G := Grid.squares (Grid.matrixGrid B)
    ∃ (i j : Fin G.length) (u v : ℚ), i ≤ j ∧
      u = (G[i].1 : ℚ) / G[i].2 ∧ v = (G[j].1 : ℚ) / G[j].2 ∧ 0 < u ∧ u ≤ v ∧
      Grid.Admissible (groupOf B) (cold c n) (Real.sqrt (u : ℝ)) ∧
      Grid.Admissible (groupOf B) (hot c n) (Real.sqrt (v : ℝ)) ∧
      0 ≤ tolerance c n u ∧
      (Real.pi / Real.log 2) * (tolerance c n u : ℝ) ≤ (hot c n : ℝ) * (v : ℝ) ∧
      (ratio (groupOf B) (origin t) (Real.sqrt (u : ℝ)) ≤ (2 : ℝ) ^ (n - labels c n) ∨
        1 / (4 * (2 : ℝ) ^ labels c n) ≤ eventProb (Draw.fairBits n)
          {w | Usable B t m (tolerance c n u) (Real.sqrt (v : ℝ)) w}) := by
  intro G
  obtain ⟨sep, fit⟩ := large.grid
  obtain ⟨i, j, u, v, ij, hi, hj, hu, huv, lo, high⟩ :=
    (Grid.matrix_grid_ordered B ind large.cold_pos (by omega : cold c n ≤ hot c n) fit).squared
  obtain ⟨nonneg, tol⟩ := tolerance_bound large hu.le huv
  refine ⟨i, j, u, v, ij, hi, hj, hu, huv, lo, high, nonneg, tol, ?_⟩
  exact le_or_gt _ _ |>.imp_right
    (actual_probability_squared B t m ind large hm hu (hu.trans_le huv))

#print axioms tolerance
#print axioms tolerance_eq
#print axioms tolerance_real
#print axioms tolerance_bound
#print axioms usable_of_light
#print axioms actual_probability
#print axioms actual_probability_squared
#print axioms grid_transition

end
end CVPRelease.ActualTags
