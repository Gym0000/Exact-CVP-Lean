module

public import GDD.Gaussian.Theta
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The smoothing parameter

`smoothingParameter Γ ε` is the infimum of the positive widths whose nonzero
dual mass is at most `ε`. The mass is antitone, continuous on positive widths,
and tends to zero at infinity. In particular the threshold equivalence holds
at equality for positive width and positive tolerance.
-/

public section

namespace GDD.Gaussian

open GDD.Lattice Filter
open scoped Real Topology

variable {n : ℕ} (Γ : Submodule ℤ (E n))

/-- The infimum of the positive widths at which the nonzero dual mass is at most `ε`. -/
noncomputable def smoothingParameter (ε : ℝ) : ℝ :=
  sInf {s : ℝ | 0 < s ∧ dualTail Γ s ≤ ε}

lemma smoothingParameter_eq_sInf (ε : ℝ) :
    smoothingParameter Γ ε = sInf {s : ℝ | 0 < s ∧ dualTail Γ s ≤ ε} := by
  unfold smoothingParameter
  rfl

variable [DiscreteTopology Γ] [IsZLattice ℝ Γ]

private lemma dualWeight_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (y : E n) :
    dualWeight t y ≤ dualWeight s y := by
  rw [dualWeight_eq_exp, dualWeight_eq_exp, Real.exp_le_exp]
  have hsquare := pow_le_pow_left₀ hs hst 2
  calc
    -π * t ^ 2 * ‖y‖ ^ 2 = -(π * ‖y‖ ^ 2) * t ^ 2 := by ring
    _ ≤ -(π * ‖y‖ ^ 2) * s ^ 2 :=
      mul_le_mul_of_nonpos_left hsquare (neg_nonpos.mpr (by positivity))
    _ = -π * s ^ 2 * ‖y‖ ^ 2 := by ring

/-- The nonzero dual mass is nonincreasing at positive widths. -/
theorem dualTail_antitone {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    dualTail Γ t ≤ dualTail Γ s := by
  rw [dualTail_eq_tsum, dualTail_eq_tsum]
  exact (summable_dualTail Γ (hs.trans_le hst)).tsum_le_tsum
    (fun y ↦ dualWeight_le hs.le hst (y.1 : E n)) (summable_dualTail Γ hs)

/-- In positive dimension the nonzero dual mass is strictly decreasing. -/
theorem dualTail_strictAntiOn (hn : 0 < n) : StrictAntiOn (dualTail Γ) (Set.Ioi 0) := by
  intro s hs t ht hst
  let b := intBasisOfLattice (dual Γ)
  let i : Fin n := ⟨0, hn⟩
  let y : {y : dual Γ // y ≠ 0} := ⟨b i, b.ne_zero i⟩
  have hy : (y.1 : E n) ≠ 0 := Submodule.coe_eq_zero.not.mpr y.2
  rw [dualTail_eq_tsum, dualTail_eq_tsum]
  refine Summable.tsum_lt_tsum (i := y) (fun z ↦ dualWeight_le hs.le hst.le (z.1 : E n)) ?_
    (summable_dualTail Γ ht) (summable_dualTail Γ hs)
  rw [dualWeight_eq_exp, dualWeight_eq_exp, Real.exp_lt_exp]
  have hneg : -(π * ‖(y.1 : E n)‖ ^ 2) < 0 :=
    neg_neg_of_pos (mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hy)))
  calc
    _ = -(π * ‖(y.1 : E n)‖ ^ 2) * t ^ 2 := by ring
    _ < -(π * ‖(y.1 : E n)‖ ^ 2) * s ^ 2 :=
      mul_lt_mul_of_neg_left (pow_lt_pow_left₀ hst hs.le two_ne_zero) hneg
    _ = _ := by ring

/-- The nonzero dual mass is continuous at each positive width. -/
theorem continuousAt_dualTail {s : ℝ} (hs : 0 < s) : ContinuousAt (dualTail Γ) s := by
  rw [ContinuousAt, show dualTail Γ = _ from funext (dualTail_eq_tsum Γ)]
  refine tendsto_tsum_of_dominated_convergence
    (f := fun t (y : {y : dual Γ // y ≠ 0}) ↦ dualWeight t (y.1 : E n))
    (g := fun y ↦ dualWeight s (y.1 : E n)) (summable_dualTail Γ (half_pos hs))
    (fun y ↦ ?_) ?_
  · simp_rw [dualWeight_eq_exp]
    exact (show Continuous (fun t : ℝ ↦ Real.exp (-π * t ^ 2 * ‖(y.1 : E n)‖ ^ 2)) by
      fun_prop).continuousAt
  · filter_upwards [le_mem_nhds (half_lt_self hs)] with t ht y
    rw [Real.norm_of_nonneg (dualWeight_nonneg _)]
    exact dualWeight_le (half_pos hs).le ht (y.1 : E n)

/-- The nonzero dual mass tends to zero as the width tends to infinity. -/
theorem tendsto_dualTail_atTop : Tendsto (dualTail Γ) atTop (𝓝 0) := by
  rw [show dualTail Γ = _ from funext (dualTail_eq_tsum Γ),
    show (0 : ℝ) = ∑' _ : {y : dual Γ // y ≠ 0}, (0 : ℝ) by simp]
  refine tendsto_tsum_of_dominated_convergence
    (f := fun t (y : {y : dual Γ // y ≠ 0}) ↦ dualWeight t (y.1 : E n))
    (g := fun _ ↦ (0 : ℝ)) (summable_dualTail Γ zero_lt_one)
    (fun y ↦ ?_) ?_
  · have hy : (y.1 : E n) ≠ 0 := by simpa using y.2
    have hneg : -(π * ‖(y.1 : E n)‖ ^ 2) < 0 :=
      neg_neg_of_pos (mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hy)))
    have hpow := (tendsto_pow_atTop (α := ℝ) two_ne_zero).const_mul_atTop_of_neg hneg
    simp_rw [dualWeight_eq_exp]
    apply Real.tendsto_exp_atBot.comp
    refine hpow.congr' (Eventually.of_forall fun t ↦ ?_)
    ring
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht y
    rw [Real.norm_of_nonneg (dualWeight_nonneg _)]
    exact dualWeight_le zero_le_one ht (y.1 : E n)

private lemma exists_dualTail_le {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ dualTail Γ s ≤ ε :=
  ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_dualTail_atTop Γ).eventually (ge_mem_nhds hε))).exists

/-- Width `s > 0` meets tolerance `ε > 0` exactly at and above the smoothing parameter. -/
theorem smoothingParameter_le_iff {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) :
    smoothingParameter Γ ε ≤ s ↔ dualTail Γ s ≤ ε := by
  have hne : {t : ℝ | 0 < t ∧ dualTail Γ t ≤ ε}.Nonempty := exists_dualTail_le Γ hε
  constructor
  · intro hη
    have habove (r : ℝ) (hr : s < r) : dualTail Γ r ≤ ε := by
      by_contra! hbad
      have hlow : r ≤ smoothingParameter Γ ε := by
        rw [smoothingParameter_eq_sInf]
        refine le_csInf hne ?_
        intro t ht
        have ht' : 0 < t ∧ dualTail Γ t ≤ ε := ht
        by_contra! htr
        exact hbad.not_ge ((dualTail_antitone Γ ht'.1 htr.le).trans ht'.2)
      exact hr.not_ge (hlow.trans hη)
    exact le_of_tendsto ((continuousAt_dualTail Γ hs).continuousWithinAt (s := Set.Ioi s))
      (eventually_mem_nhdsWithin.mono fun r hr ↦ habove r hr)
  · intro hmass
    rw [smoothingParameter_eq_sInf]
    have hbdd : BddBelow {t : ℝ | 0 < t ∧ dualTail Γ t ≤ ε} :=
      ⟨0, fun _ ht ↦ ht.1.le⟩
    exact csInf_le hbdd ⟨hs, hmass⟩

/-- Every positive width above the smoothing threshold satisfies the uniform theta bounds. -/
theorem theta_bounds_of_smoothingParameter_le {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (hη : smoothingParameter Γ ε ≤ t) (a : E n) :
    (1 - ε) * volumeFactor Γ t ≤ theta Γ t a ∧
      theta Γ t a ≤ (1 + ε) * volumeFactor Γ t :=
  theta_bounds_of_dualTail_le Γ ht ((smoothingParameter_le_iff Γ hε ht).mp hη) a

end GDD.Gaussian
