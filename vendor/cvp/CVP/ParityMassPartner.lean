module

public import CVP.ParityMassLabels
public import CVP.MoveGeometry
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Geometry of the two translates attached to a difference label

Taking a shortest point inside one parity class puts it in twice the
Voronoi cell. Its half-sum and half-difference with a global minimum
then lie in the inner cell. The two translated minima share a common
bound on the excess, without a uniqueness requirement on either side.
-/

@[expose] public section
noncomputable section
namespace CVP.ParityMass.Discrete

open CVP.MoveGeometry
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : AddSubgroup E) [DiscreteTopology K]
    {x : E} {δ t b : ℝ} {m : K}

/-- A shortest point exists in each parity class, including when the
shift lies outside the span of the lattice. -/
theorem nearest_in_class (p : E) :
    ∃ k : K, ∀ j : K, ‖p+(2:ℝ) • (k:E)‖^2 ≤ ‖p+(2:ℝ) • (j:E)‖^2 := by
  obtain ⟨k, hk⟩ := GaussianMass.nearest K ((1/2:ℝ) • p)
  have scale (j : K) : ‖p+(2:ℝ) • (j:E)‖ = 2 * ‖(1/2:ℝ) • p + j‖ := by
    have eq : p+(2:ℝ) • (j:E) = (2:ℝ) • ((1/2:ℝ) • p + j) := by module
    rw [eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨k, fun j => pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
  rw [scale, scale]
  exact mul_le_mul_of_nonneg_left (hk j) (by norm_num)

/-- A class counted by `near` has a witness which is both near and
shortest within that class. -/
theorem near_witness {i : Tag K} (hi : i ∈ near K x δ) :
    ∃ k : K, let Y := x + representative K i + (2:ℝ) • (k:E)
             ‖Y‖^2 ≤ offset K x + δ ∧ Cell (K : Set E) 2 Y := by
  classical
  obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨k, best⟩ := nearest_in_class K (x + representative K i)
  refine ⟨k, (best j).trans hj, ?_⟩
  intro v hv
  have h := best (k - ⟨v,hv⟩)
  rw [AddSubgroup.coe_sub, smul_sub, ← add_sub_assoc, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith only [h]

omit [FiniteDimensional ℝ E] [DiscreteTopology K] in
theorem nearest_cell (hm : ‖x+(m:E)‖^2 = offset K x) :
    Cell (K : Set E) 1 (x+m) := by
  intro v hv
  have h := offset_le K x (m - ⟨v,hv⟩)
  rw [AddSubgroup.coe_sub, ← add_sub_assoc, norm_sub_sq_real] at h
  linarith only [h, hm]

omit [FiniteDimensional ℝ E] [DiscreteTopology K] in
theorem inner_components {X Y : E} (hx : Cell (K : Set E) 1 X)
    (hy : Cell (K : Set E) 2 Y) :
    Cell (K : Set E) (3/2) ((1/2:ℝ) • (X+Y)) ∧
      Cell (K : Set E) (3/2) ((1/2:ℝ) • (X-Y)) := by
  constructor
  · intro v hv
    rw [real_inner_smul_left, inner_add_left]
    linarith only [hx v hv, hy v hv]
  · intro v hv
    have hneg := hy (-v) (K.neg_mem hv)
    rw [inner_neg_right, norm_neg] at hneg
    rw [real_inner_smul_left, inner_sub_left]
    linarith only [hx v hv, hneg]

omit [FiniteDimensional ℝ E] [DiscreteTopology K] in
/-- Both signs of a sum of the two components lie in the original translate. -/
theorem both_signs (x : E) (h u v : K) :
    let c := halfPoint x h + u
    let f := halfPoint (0:E) h + v
    c+f = x + ((h+u+v : K) : E) ∧ c-f = x + ((u-v : K) : E) := by
  simp only [halfPoint, AddSubgroup.coe_add, AddSubgroup.coe_sub, zero_add]
  constructor <;> module

/-- The sum of the two translated minima dominates the original minimum. -/
theorem minima_lower (x : E) (h : K) :
    offset K x ≤ offset K (halfPoint x h) + offset K (halfPoint (0:E) h) := by
  obtain ⟨u, hu⟩ := attained K (halfPoint x h)
  obtain ⟨v, hv⟩ := attained K (halfPoint (0:E) h)
  have law := parallelogram_law_with_norm ℝ (halfPoint x h + (u:E)) (halfPoint (0:E) h + (v:E))
  rw [(both_signs K x h u v).1, (both_signs K x h u v).2, hu, hv] at law
  linarith only [law, offset_le K x (h+u+v), offset_le K x (u-v)]

/-- A tag surviving both mass tests provides a near pair of inner points.
The output's sum is the prescribed minimum, not merely a point of the
same length. The two excesses and the mismatch of the minima share the
same allowance. -/
theorem light_witness (hm : ‖x+(m:E)‖^2 = offset K x) {j : Tag K}
    (hj : j ∈ light K x m δ t b) :
    let a := halfPoint x (representative K j)
    let d := halfPoint (0:E) (representative K j)
    ratio K a t ≤ b ∧ ratio K d t ≤ b ∧
      ∃ u v : K, let c := a + u
                 let f := d + v
                 c + f = x + m ∧ Cell (K : Set E) (3/2) c ∧ Cell (K : Set E) (3/2) f ∧
                   ‖c‖^2 ≤ offset K a + δ/2 ∧ ‖f‖^2 ≤ offset K d + δ/2 ∧
                   offset K a + offset K d ≤ offset K x + δ/2 := by
  obtain ⟨ha, small⟩ := Finset.mem_filter.mp hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨k, nearY, hy⟩ := near_witness K hi
  obtain ⟨u, v, hc, hf⟩ := split_pair K x m i k
  let X := x + (m:E)
  let Y := x + representative K i + (2:ℝ) • (k:E)
  let a := halfPoint x (representative K (label K m i))
  let d := halfPoint (0:E) (representative K (label K m i))
  have sum : a + (u:E) + (d + (v:E)) = X := by
    change (1/2:ℝ) • (X+Y) = a + u at hc
    change (1/2:ℝ) • (X-Y) = d + v at hf
    rw [← hc, ← hf]
    module
  have diff : a + (u:E) - (d + (v:E)) = Y := by
    change (1/2:ℝ) • (X+Y) = a + u at hc
    change (1/2:ℝ) • (X-Y) = d + v at hf
    rw [← hc, ← hf]
    module
  have law := parallelogram_law_with_norm ℝ (a + (u:E)) (d + (v:E))
  rw [sum, diff] at law
  have hXY : ‖X‖^2 = offset K x := hm
  have hY : ‖Y‖^2 ≤ offset K x + δ := nearY
  have allowance : ‖a+(u:E)‖^2 + ‖d+(v:E)‖^2 ≤ offset K x + δ/2 := by
    linarith only [law, hXY, hY]
  have lower : offset K x ≤ offset K a + offset K d := minima_lower K x _
  have sideA := offset_le K a u
  have sideB := offset_le K d v
  obtain ⟨c₁,c₂⟩ := inner_components K (nearest_cell K hm) hy
  rw [hc] at c₁
  rw [hf] at c₂
  refine ⟨small.1, small.2, u, v, sum, c₁, c₂, ?_, ?_, ?_⟩
  · change ‖a+(u:E)‖^2 ≤ offset K a + δ/2
    linarith only [allowance, lower, sideB]
  · change ‖d+(v:E)‖^2 ≤ offset K d + δ/2
    linarith only [allowance, lower, sideA]
  · change offset K a + offset K d ≤ offset K x + δ/2
    linarith only [allowance, sideA, sideB]

end CVP.ParityMass.Discrete
