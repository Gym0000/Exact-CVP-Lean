module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Geometry of correction by a fixed move table

The covering hypothesis in the fixed-move lemma is a property of the table,
independent of the target. The algorithm only needs a shortest candidate.
The convex weights in the comparison proof are never inputs to the algorithm.
-/

@[expose] public section

namespace CVP.MoveGeometry

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L Z : Set E} {x y y' v v' : E} {R Δ : ℝ}

/-- Condition (A) for one ideal move. Here and below, radii are squared. -/
def Covered (Z : Set E) (v : E) : Prop :=
  v ∈ convexHull ℝ {z | z ∈ Z ∧ ‖z - v‖ ^ 2 ≤ 3 / 16 * ‖v‖ ^ 2}

/-- Half-space description of the closed Voronoi cell scaled by `c`. -/
def Cell (L : Set E) (c : ℝ) (x : E) : Prop :=
  ∀ v ∈ L, 2 * ⟪x, v⟫_ℝ ≤ c * ‖v‖ ^ 2

/-- In particular the zero move is covered once the caller inserts it. -/
theorem covered_of_mem (h : v ∈ Z) : Covered Z v := by
  apply subset_convexHull ℝ _
  refine ⟨h, ?_⟩
  rw [sub_self, norm_zero]
  linarith only [sq_nonneg ‖v‖]

/-- Covers persist when the short table is extended to the long one. -/
theorem Covered.mono {Z' : Set E} (h : Covered Z v) (hsub : Z ⊆ Z') : Covered Z' v := by
  unfold Covered at h ⊢
  refine convexHull_mono ?_ h
  exact fun _ hz => ⟨hsub hz.1, hz.2⟩

/-- Equivalence with dilation of the ordinary nearest-point region of zero. -/
theorem cell_iff_dilation {a : ℝ} (ha : 0 < a) :
    Cell L a x ↔ ∃ q : E, (∀ v ∈ L, ‖q‖ ≤ ‖q - v‖) ∧ x = a • q := by
  have scaled (q : E) : Cell L a (a • q) ↔ ∀ v ∈ L, ‖q‖ ≤ ‖q - v‖ := by
    refine forall_congr' fun v => forall_congr' fun _ => ?_
    rw [real_inner_smul_left, mul_left_comm, mul_le_mul_iff_right₀ ha,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real]
    constructor <;> intro h <;> linarith only [h]
  constructor
  · intro h
    have hx : x = a • a⁻¹ • x := (smul_inv_smul₀ ha.ne' x).symm
    exact ⟨a⁻¹ • x, (scaled _).mp (hx ▸ h), hx⟩
  · rintro ⟨q, h, rfl⟩
    exact (scaled q).mpr h

private theorem sub_double_sq (y v : E) :
    ‖y - (2 : ℝ) • v‖ ^ 2 = ‖y‖ ^ 2 - 4 * ⟪y, v⟫_ℝ + 4 * ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- The cross term vanishes for every target at the same barycentre. -/
theorem average_identity {ι : Type*} (s : Finset ι) (p : ι → ℝ) (z : ι → E)
    (hp : ∑ i ∈ s, p i = 1) (hv : ∑ i ∈ s, p i • z i = v) (y : E) :
    ∑ i ∈ s, p i * ‖y - (2 : ℝ) • z i‖ ^ 2 =
      ‖y - (2 : ℝ) • v‖ ^ 2 + 4 * ∑ i ∈ s, p i * ‖z i - v‖ ^ 2 := by
  let r := y - (2 : ℝ) • v
  have cancel : ∑ i ∈ s, p i * ⟪r, z i - v⟫_ℝ = 0 := by
    simp_rw [← real_inner_smul_right]
    rw [← inner_sum]
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hv, hp, one_smul, sub_self, inner_zero_right]
  calc
    _ = ∑ i ∈ s, (p i * ‖r‖ ^ 2 - 4 * (p i * ⟪r, z i - v⟫_ℝ) +
          4 * (p i * ‖z i - v‖ ^ 2)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have shift : y - (2 : ℝ) • z i = r - (2 : ℝ) • (z i - v) := by
        dsimp [r]
        rw [smul_sub]
        abel
      rw [shift, sub_double_sq]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, cancel, ← Finset.mul_sum, hp, one_mul, mul_zero, sub_zero]

/-- The minimum of the actual scores obeys (B), even when the ideal move
`v` does not occur in the table. -/
theorem comparison (hcov : Covered Z v)
    (hbest : ∀ z ∈ Z, ‖y'‖ ^ 2 ≤ ‖y - (2 : ℝ) • z‖ ^ 2) :
    ‖y'‖ ^ 2 ≤ ‖y - (2 : ℝ) • v‖ ^ 2 + 3 / 4 * ‖v‖ ^ 2 := by
  rw [Covered, convexHull_eq] at hcov
  obtain ⟨ι, s, p, z, hpos, hp, hz, hv⟩ := hcov
  rw [Finset.centerMass, hp, inv_one, one_smul] at hv
  have err : ∑ i ∈ s, p i * ‖z i - v‖ ^ 2 ≤ 3 / 16 * ‖v‖ ^ 2 := by
    calc
      _ ≤ ∑ i ∈ s, p i * (3 / 16 * ‖v‖ ^ 2) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hz i hi).2 (hpos i hi)
      _ = _ := by rw [← Finset.sum_mul, hp, one_mul]
  calc
    _ = ∑ i ∈ s, p i * ‖y'‖ ^ 2 := by rw [← Finset.sum_mul, hp, one_mul]
    _ ≤ ∑ i ∈ s, p i * ‖y - (2 : ℝ) • z i‖ ^ 2 :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hbest _ (hz i hi).1) (hpos i hi)
    _ = _ := average_identity s p z hp hv y
    _ ≤ _ := by linarith only [err]

/-- The inner cell leaves a full squared error of slack in the parity class. -/
theorem inner_margin (hcell : Cell L (3 / 2) x) (hneg : -v ∈ L) :
    ‖v‖ ^ 2 ≤ ‖x + (2 : ℝ) • v‖ ^ 2 - ‖x‖ ^ 2 := by
  have h := hcell _ hneg
  rw [inner_neg_right, norm_neg] at h
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [h]

/-- Deduplication by shortest representative in a parity class cannot
discard an inner point in favour of a different point of that class. -/
theorem inner_strict (hcell : Cell L (3 / 2) x) (hneg : -v ∈ L) (hne : v ≠ 0) :
    ‖x‖ ^ 2 < ‖x + (2 : ℝ) • v‖ ^ 2 := by
  exact sub_pos.mp ((sq_pos_of_pos (norm_pos_iff.mpr hne)).trans_le (inner_margin hcell hneg))

/-- A fixed table contracts the squared displacement from an inner point. -/
theorem contraction (hcov : Covered Z v) (hcell : Cell L (3 / 2) x) (hneg : -v' ∈ L)
    (hbest : ∀ z ∈ Z, ‖x + (2 : ℝ) • v'‖ ^ 2 ≤
      ‖x + (2 : ℝ) • v - (2 : ℝ) • z‖ ^ 2) :
    ‖v'‖ ^ 2 ≤ 3 / 4 * ‖v‖ ^ 2 := by
  have h := comparison hcov hbest
  rw [add_sub_cancel_right] at h
  linarith only [h, inner_margin hcell hneg]

/-- A stopped record within tolerance lies in the scaled outer cell.
Small moves use the table and large moves use the tolerance directly. -/
theorem stopped_cell (hc : ∀ v ∈ L, ‖v‖ ^ 2 ≤ R → Covered Z v)
    (hstop : ∀ z ∈ Z, ‖y‖ ^ 2 ≤ ‖y - (2 : ℝ) • z‖ ^ 2)
    (hnear : ∀ v ∈ L, ‖y‖ ^ 2 ≤ ‖y - v‖ ^ 2 + Δ) (hd : Δ ≤ R) :
    Cell L (19 / 8) y := by
  intro v hv
  by_cases small : ‖v‖ ^ 2 ≤ R
  · have h := comparison (hc v hv small) hstop
    rw [sub_double_sq] at h
    linarith only [h]
  · have h := hnear v hv
    rw [norm_sub_sq_real] at h
    linarith only [h, hd, not_le.mp small, sq_nonneg ‖v‖]

/-- The outer region used in the two-table argument, in geometric form. -/
theorem stopped_cell_three (hc : ∀ v ∈ L, ‖v‖ ^ 2 ≤ R → Covered Z v)
    (hstop : ∀ z ∈ Z, ‖y‖ ^ 2 ≤ ‖y - (2 : ℝ) • z‖ ^ 2)
    (hnear : ∀ v ∈ L, ‖y‖ ^ 2 ≤ ‖y - v‖ ^ 2 + Δ) (hd : Δ ≤ R) :
    ∃ q : E, (∀ v ∈ L, ‖q‖ ≤ ‖q - v‖) ∧ y = (3 : ℝ) • q := by
  apply (cell_iff_dilation (by norm_num : (0 : ℝ) < 3)).mp
  intro v hv
  exact (stopped_cell hc hstop hnear hd v hv).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

end CVP.MoveGeometry
