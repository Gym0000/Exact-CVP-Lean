module

public import CVP.GaussianRatio
public import CVP.EnergyTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Growth, tails and the mass comparison for a projected lattice

An intrinsic exponent controls both the logarithmic variation and
the fraction of mass discarded beyond a squared-distance cutoff.
No lower bound on the shortest vector enters the estimates.
-/

@[expose] public section
noncomputable section
namespace CVP.GaussianMass
open RankGap
open ParityMass.Discrete (rank)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : AddSubgroup E) [DiscreteTopology L] {s v : ℝ}

theorem growth (hs : 0 < s) (hsv : s ≤ v) :
    mass (L:Set E) v ≤ (v/s)^rank L * mass (L:Set E) s := by
  have hv := hs.trans_le hsv
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm (v ^ rank L)]
  exact (div_le_div_iff₀ (pow_pos hv _) (pow_pos hs _)).mp (intrinsic_growth L hs hsv)

theorem mass_increases (hs : 0 < s) (hsv : s ≤ v) :
    mass (L:Set E) s ≤ mass (L:Set E) v :=
  Summable.tsum_le_tsum (fun x => weight_mono hs hsv (x:E))
    (finite_mass L hs) (finite_mass L (hs.trans_le hsv))

theorem logRatio_variation (hs : 0 < s) (hsv : s ≤ v) :
    |logRatio L v - logRatio L s| ≤ (rank L:ℝ) * Real.logb 2 (v/s) := by
  have hv := hs.trans_le hsv
  have ps := mass_pos (finite_mass L hs)
  have pv := mass_pos (finite_mass L hv)
  have ps' := mass_pos (finite_mass L (half_pos hs))
  have pv' := mass_pos (finite_mass L (half_pos hv))
  have hbase : (1:ℝ) < 2 := by norm_num
  have h₁ := Real.logb_le_logb_of_le hbase pv (growth L hs hsv)
  have h₂ := Real.logb_le_logb_of_le hbase ps'
    (mass_increases L (half_pos hs) (by linarith : s/2 ≤ v/2))
  rw [Real.logb_mul (by positivity) ps.ne', Real.logb_pow] at h₁
  rw [abs_of_nonneg (sub_nonneg.mpr (logRatio_mono L hs hsv)), logRatio, logRatio,
    Real.logb_div pv.ne' pv'.ne', Real.logb_div ps.ne' ps'.ne']
  linarith only [h₁,h₂]

/-- The cutoff includes the boundary. The shift is allowed outside the span. -/
theorem shifted_tail (hs : 0 < s) (hsv : s ≤ v) (x : E) (D : ℝ) :
    (∑' i : {k : L // D ≤ ‖x+(k:E)‖^2}, weight s (x+(i.val:E))) ≤
      Real.exp (-(Real.pi/s^2 - Real.pi/v^2)*D) * shifted L v x := by
  let f := fun k : L => ‖x+(k:E)‖^2
  have eq (t : ℝ) (i : L) : weight t (x+(i:E)) = Real.exp (-(Real.pi/t^2)*f i) := by
    unfold weight f; congr 1; ring
  have sum := summable L (hs.trans_le hsv) x
  simp_rw [eq] at sum
  have hab : Real.pi/v^2 ≤ Real.pi/s^2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (pow_le_pow_left₀ hs.le hsv _)
  rw [shifted]
  simp_rw [eq]
  exact EnergyTail.energy_tail_bound f _ _ D hab sum

theorem tail_fraction (hs : 0 < s) (hsv : s ≤ v) (D : ℝ) :
    (∑' i : {k : L // D ≤ ‖(k:E)‖^2}, weight s (i.val:E)) / mass (L:Set E) s ≤
      Real.exp (-(Real.pi/s^2 - Real.pi/v^2)*D) * (v/s)^rank L := by
  have h := shifted_tail L hs hsv 0 D
  have eq : (fun k : L => D ≤ ‖(0:E)+k‖^2) = (fun k : L => D ≤ ‖(k:E)‖^2) := by simp
  have e : (∑' i : {k : L // D ≤ ‖(0:E)+k‖^2}, weight s (i.val:E)) =
      ∑' i : {k : L // D ≤ ‖(k:E)‖^2}, weight s (i.val:E) := by
    exact congrArg (fun pred : L → Prop =>
      ∑' i : Subtype pred, weight s (i.val:E)) eq
  simp only [zero_add, shift_zero] at h
  rw [e] at h
  rw [div_le_iff₀ (mass_pos (finite_mass L hs)), mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (growth L hs hsv) (Real.exp_pos _).le)

/-- The conventional half-exponent tail estimate. -/
theorem half_tail (hs : 0 < s) (D : ℝ) :
    (∑' i : {k : L // D ≤ ‖(k:E)‖^2}, weight s (i.val:E)) / mass (L:Set E) s ≤
      Real.exp (-Real.pi * D / (2*s^2)) * Real.sqrt 2 ^ rank L := by
  have h₂ : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h := tail_fraction L hs (le_mul_of_one_le_left hs.le h₂) D
  rw [mul_div_cancel_right₀ _ hs.ne', mul_pow, Real.sq_sqrt (by norm_num)] at h
  exact h.trans_eq (by congr 2; ring)

/-- The two formerly external analytic fields of a rank window follow
from discreteness. Only the sampling and wide-fiber inputs are left. -/
theorem window_estimates {n : ℕ} {xs : List E} {r a w : ℝ}
    (ha : 0 < a) (haw : a ≤ w)
    (mid : mass (L:Set E) a ≤ 4 * mass (slice L (spaceAt n xs a) : Set E) a)
    (large : mass (L:Set E) w ≤ 4 * mass (slice L (spaceAt n xs w) : Set E) w)
    (wide₀ : ∃ d, Wide (slice L (spaceAt n xs r)) (spaceAt n xs r) d a ∧
      Wide (slice L (spaceAt n xs r)) (spaceAt n xs r) d w)
    (wide₁ : ∃ d, Wide (slice L (spaceAt n xs a)) (spaceAt n xs a) d w) :
    WindowEstimates L xs n r a w :=
  ⟨finite_mass L (ha.trans_le haw), mid, large,
    slice_growth L _ ha haw, wide₀, wide₁⟩

end CVP.GaussianMass
