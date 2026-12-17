module

public import CVP.UsableLabel
public import CVP.SignedPerimeter
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

public section
namespace CVP.Recombination
open ParityMass ParityMass.Discrete MoveGeometry Parameters SameCode Sumset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem endpoints_both
    (L : AddSubgroup E) (x a b : E)
    (X Y : Finset E) (D e : ℝ)
    (hab : a + b - x ∈ L)
    (hab' : a - b - x ∈ L)
    (hX : ∀ p ∈ X, p - a ∈ L)
    (hY : ∀ q ∈ Y, q - b ∈ L)
    (hD : ∀ l ∈ L, D ≤ ‖x + l‖ ^ 2)
    (hupper : ∀ p ∈ X, ∀ q ∈ Y, ‖p‖ ^ 2 + ‖q‖ ^ 2 ≤ D + e)
    (hcX : ∀ p ∈ X, Cell L 3 p)
    (hcY : ∀ q ∈ Y, Cell L 3 q) :
    Endpoints L X Y D e ∧ Endpoints L Y X D e := by
  -- Every point in the coset x + L satisfies the lower bound.
  have hbound : ∀ z : E, z - x ∈ L → D ≤ ‖z‖ ^ 2 := by
    intro z hz
    have h := hD (z - x) hz
    rwa [show x + (z - x) = z by abel] at h

  -- Both translated sums and differences belong to x + L.
  have hlower : ∀ p ∈ X, ∀ q ∈ Y, ∀ l ∈ L,
      D ≤ ‖p + q + l‖ ^ 2 ∧ D ≤ ‖p - q + l‖ ^ 2 := by
    intro p hp q hq l hl
    constructor
    · apply hbound
      rw [show p + q + l - x =
        (p - a) + (q - b) + (a + b - x) + l by abel]
      exact L.add_mem
        (L.add_mem (L.add_mem (hX p hp) (hY q hq)) hab) hl
    · apply hbound
      rw [show p - q + l - x =
        (p - a) - (q - b) + (a - b - x) + l by abel]
      exact L.add_mem
        (L.add_mem (L.sub_mem (hX p hp) (hY q hq)) hab') hl

  -- Cell L 3 implies Cell L 6 by nonnegativity of squared norms.
  have hcell : ∀ z : E, Cell L 3 z → Cell L 6 z := by
    intro z hz v hv
    exact (hz v hv).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg ‖v‖))

  have hXY : Endpoints L X Y D e :=
    { lower := hlower
      upper := hupper
      leftCell := fun p hp => hcell p (hcX p hp)
      rightCell := fun q hq => hcell q (hcY q hq) }

  refine ⟨hXY, ?_⟩
  refine
    { lower := ?_
      upper := ?_
      leftCell := hXY.rightCell
      rightCell := hXY.leftCell }
  · intro q hq p hp l hl
    constructor
    · rw [add_comm q p]
      exact (hlower p hp q hq l hl).1
    · -- q - p + l = -(p - q + (-l)), with -l ∈ L.
      rw [show q - p + l = -(p - q + (-l)) by abel, norm_neg]
      exact (hlower p hp q hq (-l) (L.neg_mem hl)).2
  · intro q hq p hp
    rw [add_comm (‖q‖ ^ 2) (‖p‖ ^ 2)]
    exact hupper p hp q hq

/-- Both orientations satisfy the signed hypotheses, and the same
designated minimum occurs in the two concrete tables. -/
theorem split_endpoints [FiniteDimensional ℝ E] (K : AddSubgroup E) [DiscreteTopology K]
    {x : E} {m : K} {j : Tag K} {H t r : ℝ}
    (hm : ‖x+(m:E)‖^2 = offset K x) (hj : j ∈ light K x m (2*H) t r)
    {U V : Finset E}
    (tu : ParityTable K (halfPoint x (representative K j)) U)
    (tv : ParityTable K (halfPoint 0 (representative K j)) V)
    (nu : ContainsNear K (halfPoint x (representative K j)) H U)
    (nv : ContainsNear K (halfPoint 0 (representative K j)) H V)
    (cu : ∀ p ∈ U, Cell K 3 p) (cv : ∀ q ∈ V, Cell K 3 q) :
    (∃ p ∈ U, ∃ q ∈ V, p+q = x+m) ∧
      Endpoints K U V (offset K x) (3*H) ∧ Endpoints K V U (offset K x) (3*H) := by
  obtain ⟨hit, upper⟩ := (usable K hm hj).2.2 U V nu nv
  refine ⟨hit, endpoints_both K x _ _ U V _ _ ?_ ?_ tu.translated tv.translated
    (fun l hl => offset_le K x ⟨l,hl⟩) upper cu cv⟩
  · convert (representative K j).property using 1
    unfold halfPoint
    module
  · convert K.zero_mem using 1
    unfold halfPoint
    module

end CVP.Recombination
