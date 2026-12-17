module

/-
Copyright (c) 2026 FasterSVP and GDD formalization contributors. All rights reserved.
Released under Apache 2.0 license.
-/

public import GDD.Lattice.Count
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Shortest vectors and Euclidean packing for the initialization bounds -/

public section

namespace GDD.External.GFH

open GDD.Lattice MeasureTheory Metric
open scoped ENNReal

variable {n : ℕ}

lemma lattice_closedBall_finite (L : Submodule ℤ (E n)) [DiscreteTopology L] (r : ℝ) :
    (closedBall (0 : E n) r ∩ (L : Set (E n))).Finite :=
  Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
    Metric.isBounded_closedBall (AddSubgroup.isClosed_of_discreteTopology (U := L.toAddSubgroup))

lemma firstMinimum_le_norm {L : Submodule ℤ (E n)} {x : E n} (hx : x ∈ L) (h0 : x ≠ 0) :
    firstMinimum L ≤ ‖x‖ := by
  rw [firstMinimum_eq_sInf]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨x, hx, h0, rfl⟩

/-- A discrete submodule with a nonzero point attains its first minimum. -/
theorem firstMinimum_attained (L : Submodule ℤ (E n)) [DiscreteTopology L]
    (hL : ∃ x ∈ L, x ≠ 0) : ∃ x ∈ L, x ≠ 0 ∧ ‖x‖ = firstMinimum L := by
  obtain ⟨x₀, hx₀L, hx₀⟩ := hL
  let S : Set (E n) := (closedBall 0 ‖x₀‖ ∩ (L : Set (E n))) \ {0}
  have hfin : S.Finite := (lattice_closedBall_finite L ‖x₀‖).subset Set.sdiff_subset
  have hmem : x₀ ∈ S := ⟨⟨by simp, hx₀L⟩, hx₀⟩
  obtain ⟨x, hx, hmin⟩ := Set.exists_min_image S norm hfin ⟨x₀, hmem⟩
  refine ⟨x, hx.1.2, hx.2, le_antisymm ?_ (firstMinimum_le_norm hx.1.2 hx.2)⟩
  rw [firstMinimum_eq_sInf]
  refine le_csInf ⟨‖x₀‖, ?_⟩ ?_
  · exact ⟨x₀, hx₀L, hx₀, rfl⟩
  rintro _ ⟨y, hy, hy₀, rfl⟩
  by_cases hl : ‖y‖ ≤ ‖x₀‖
  · exact hmin y ⟨⟨by simpa [dist_zero_right] using hl, hy⟩, hy₀⟩
  · exact (hmin x₀ hmem).trans (le_of_not_ge hl)

lemma basis_has_nonzero_point (B : Basis n) (hn : 1 ≤ n) : ∃ x ∈ B.points, x ≠ 0 := by
  let i : Fin n := ⟨0, by omega⟩
  refine ⟨B.realBasis i, ?_, B.realBasis.ne_zero i⟩
  rw [B.points_eq_span]
  exact Submodule.subset_span (Set.mem_range_self i)

lemma firstMinimum_pos (B : Basis n) (hn : 1 ≤ n) : 0 < firstMinimum B.points := by
  obtain ⟨x, _, hx₀, he⟩ := firstMinimum_attained B.points (basis_has_nonzero_point B hn)
  rw [← he]
  exact norm_pos_iff.mpr hx₀

lemma shortVectors_finite (L : Submodule ℤ (E n)) [DiscreteTopology L] (R : ℝ) :
    (shortVectors L R).Finite := by
  refine (lattice_closedBall_finite L (R * firstMinimum L)).subset ?_
  intro x hx
  exact ⟨by simpa [dist_zero_right] using hx.2.2, hx.1⟩

/-- Packing of any finite separated subset of a Euclidean closed ball. -/
theorem separated_card_le (S : Finset (E n)) {d R : ℝ} (hd : 0 < d) (hR : 0 ≤ R)
    (hball : ∀ x ∈ S, ‖x‖ ≤ R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ dist x y) :
    (S.card : ℝ) ≤ (1 + 2 * R / d) ^ n := by
  classical
  let μ : Measure (E n) := volume
  let r := d / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hunit₀ : μ (ball (0 : E n) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hunitTop : μ (ball (0 : E n) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hdisj : (↑S : Set (E n)).PairwiseDisjoint fun x ↦ ball x r := by
    intro x hx y hy hne
    apply ball_disjoint_ball
    have h := hsep x hx y hy hne
    dsimp [r]
    linarith
  have hsub : (⋃ x ∈ S, ball x r) ⊆ ball (0 : E n) (R + r) := by
    intro y hy
    simp only [Set.mem_iUnion, exists_prop] at hy
    obtain ⟨x, hx, hyx⟩ := hy
    have h₁ := mem_ball.mp hyx
    have h₂ := dist_triangle y x 0
    rw [dist_zero_right x] at h₂
    exact mem_ball.mpr (by linarith [hball x hx])
  have hmeas (x : E n) {a : ℝ} (ha : 0 < a) :
      μ (ball x a) = ENNReal.ofReal (a ^ n) * μ (ball 0 1) := by
    rw [Measure.addHaar_ball_of_pos μ x ha, finrank_euclideanSpace_fin]
  have hvol : (S.card : ℝ≥0∞) * ENNReal.ofReal (r ^ n) * μ (ball 0 1) ≤
      ENNReal.ofReal ((R + r) ^ n) * μ (ball 0 1) := by
    calc
      _ = ∑ _x ∈ S, ENNReal.ofReal (r ^ n) * μ (ball 0 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = ∑ x ∈ S, μ (ball x r) := (Finset.sum_congr rfl fun x _ ↦ hmeas x hr).symm
      _ = μ (⋃ x ∈ S, ball x r) :=
        (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball).symm
      _ ≤ μ (ball (0 : E n) (R + r)) := measure_mono hsub
      _ = _ := hmeas _ (by positivity)
  have hc := (ENNReal.mul_le_mul_iff_left hunit₀ hunitTop).mp hvol
  have hc' : (S.card : ℝ) * r ^ n ≤ (R + r) ^ n := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have hb := (le_div_iff₀ (pow_pos hr n)).mpr hc'
  rw [← div_pow, show (R + r) / r = 1 + 2 * R / d by dsimp [r]; field_simp; ring] at hb
  exact hb

/-- The elementary lattice count, uniform over all nonnegative radii. -/
theorem packing_bound (L : Submodule ℤ (E n)) [DiscreteTopology L]
    (hd : 0 < firstMinimum L) {R : ℝ} (hR : 0 ≤ R) :
    ((shortVectors L R).ncard : ℝ) ≤ (1 + 2 * R) ^ n := by
  classical
  have hfin := shortVectors_finite L R
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hc := separated_card_le hfin.toFinset hd (mul_nonneg hR hd.le)
    (fun x hx ↦ (hfin.mem_toFinset.mp hx).2.2)
    (fun x hx y hy hne ↦ by
      rw [dist_eq_norm]
      exact firstMinimum_le_norm (L.sub_mem (hfin.mem_toFinset.mp hx).1
        (hfin.mem_toFinset.mp hy).1) (sub_ne_zero.mpr hne))
  rwa [show 2 * (R * firstMinimum L) / firstMinimum L = 2 * R by
    field_simp] at hc

end GDD.External.GFH
