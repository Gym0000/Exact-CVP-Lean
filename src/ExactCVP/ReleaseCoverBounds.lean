import ExactCVP.ReleaseCoverSelect

/-!
# Cubic windows at the auxiliary sampling width

The rank used in the counting estimate is the current rank. Only the window
and scale separation use the original rank. The mass budget absorbs the extra
factor of two in the cubic counting estimate.
-/

namespace CVPRelease.Cover

open CVP.RankGap CVP.ParityMass CVP.IntegerAveraging

/-- Number of independent capped executions for an error of at most 2⁻ᵏ. -/
def repetitions (n w k : ℕ) : ℕ := 16 * Nat.pow 2 w * (n + w + k + 1)

theorem repetitions_eq (n w k : ℕ) :
    repetitions n w k = 16 * 2 ^ w * (n + w + k + 1) := rfl

noncomputable section

variable {n n₀ N w k R : ℕ} {q Q s' : ℝ}

/-- The strong scale inequality already gives positivity. -/
theorem width_pos (hq : 0 < q) (hn₀ : 4 ≤ n₀)
    (hQ : 2 * (n₀ : ℝ) ≤ Q) (hscale : Q ^ 2 * q ≤ s') : 0 < s' := by
  have hn : (4 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
  have hp : 0 < Q := by linarith only [hQ, hn]
  exact lt_of_lt_of_le (by positivity) hscale

variable {E : Type*} [NormedAddCommGroup E] (K : AddSubgroup E)
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology K]

/-- Every member of the original cubic window costs at most one bit of
excess at the sampling width, including members exactly on its boundary. -/
theorem excess_le_one (t : E) (hq : 0 < q) (hn₀ : 4 ≤ n₀)
    (hQ : 2 * (n₀ : ℝ) ≤ Q) (hscale : Q ^ 2 * q ≤ s')
    {v : K} (hv : v ∈ Projected.A K (-t) q ((n₀ : ℝ) ^ 3)) :
    Neighborhood.excess (offset K (-t)) s' (-t + (v : E)) ≤ 1 := by
  have hwidth := width_pos hq hn₀ hQ hscale
  have hn : (4 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
  have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hl' : 0 < Real.log 2 := by linarith only [hl]
  have hc : Real.pi / Real.log 2 ≤ 16 * (n₀ : ℝ) := by
    rw [div_le_iff₀ hl']
    nlinarith only [Real.pi_lt_four, hl, hn]
  have hgap := sub_le_iff_le_add'.mpr ((Projected.mem_A ..).mp hv)
  have hs : (2 * (n₀ : ℝ)) ^ 2 * q ≤ s' :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hQ 2) hq.le).trans hscale
  rw [Neighborhood.excess, div_le_iff₀ (by positivity), one_mul]
  calc
    _ ≤ Real.pi / Real.log 2 * ((n₀ : ℝ) ^ 3 * q ^ 2) :=
      mul_le_mul_of_nonneg_left hgap (div_nonneg Real.pi_pos.le hl'.le)
    _ ≤ 16 * (n₀ : ℝ) * ((n₀ : ℝ) ^ 3 * q ^ 2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ((2 * (n₀ : ℝ)) ^ 2 * q) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hs 2

/-- The parity count costs only the current dimension. In particular the
statement allows rank zero and does not require a positive lower rank. -/
theorem card_le (b : K ≃+ Vec n) (t : E) [NeZero N]
    (hq : 0 < q) (hn₀ : 4 ≤ n₀) (hQ : 2 * (n₀ : ℝ) ≤ Q) (hscale : Q ^ 2 * q ≤ s')
    (light : 2 * N * mass (K : Set E) s' ≤ (2 : ℝ) ^ w) :
    ((Projected.A K (-t) q ((n₀ : ℝ) ^ 3)).card : ℝ) ≤ (2 : ℝ) ^ (n + w) := by
  have hc := Projected.card_A_cubic K (-t) hq hn₀ hQ ((mul_comm q _).trans_le hscale)
  rw [Grid.rank_of_coords K b, pow_succ (2 : ℝ) n, mul_assoc] at hc
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hm := mass_pos (CVP.GaussianMass.finite_mass K (width_pos hq hn₀ hQ hscale))
  rw [pow_add]
  refine hc.trans (mul_le_mul_of_nonneg_left (le_trans ?_ light) (by positivity))
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hN) hm.le

/-- Conversion from an exponential union bound to a dyadic bound. Even the
budget without the final spare unit suffices. -/
theorem dyadic_of_budget {c : ℝ} (hc : c ≤ (2 : ℝ) ^ (n + w))
    (hR : 16 * 2 ^ w * (n + w + k) ≤ R) :
    c * Real.exp (-(R : ℝ) / (16 * 2 ^ w)) ≤ 1 / (2 : ℝ) ^ k := by
  have ht : ((n + w + k : ℕ) : ℝ) ≤ (R : ℝ) / (16 * 2 ^ w) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast hR
  have he : (2 : ℝ) ^ (n + w + k) ≤ Real.exp ((R : ℝ) / (16 * 2 ^ w)) := by
    refine (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _).trans ?_
    rw [← Real.exp_nat_mul, mul_one, Real.exp_le_exp]
    exact ht
  rw [neg_div, Real.exp_neg, ← one_div]
  calc
    _ ≤ (2 : ℝ) ^ (n + w) * (1 / (2 : ℝ) ^ (n + w + k)) :=
      mul_le_mul hc (one_div_le_one_div_of_le (by positivity) he) (by positivity) (by positivity)
    _ = _ := by rw [pow_add _ (n + w)]; field_simp

theorem dyadic {c : ℝ} (hc : c ≤ (2 : ℝ) ^ (n + w)) (k : ℕ) :
    c * Real.exp (-(repetitions n w k : ℝ) / (16 * 2 ^ w)) ≤ 1 / (2 : ℝ) ^ k :=
  dyadic_of_budget hc (Nat.mul_le_mul_left _ (Nat.le_succ _))

end

end CVPRelease.Cover
