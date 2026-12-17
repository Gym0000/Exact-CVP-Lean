import ExactCVP.ReleaseNeighborhoodTail

/-!
# Opposite displacements in a parity class

Restrict negation to the closed neighborhood and sum the two orientations
of each displacement. This counts the zero displacement correctly without
ever choosing representatives of the sign orbits.
-/

noncomputable section
namespace CVPRelease.Neighborhood

open CVP CVP.RankGap CVP.ParityMass

variable {E : Type*} [NormedAddCommGroup E] (L : AddSubgroup E)
    {D s : ℝ} {d : ℕ} {y : E}

/-- Base-two energy exponent relative to the squared minimum D. -/
def excess (D s : ℝ) (y : E) : ℝ :=
  (Real.pi / Real.log 2) * (‖y‖^2 - D) / s^2

theorem energy_eq (D s : ℝ) (y : E) :
    energy D s y = (2 : ℝ)^(-excess D s y) := by
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [energy, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), excess]
  congr 1
  field_simp

theorem energy_lower (hy : excess D s y ≤ d) : 1 / (2 : ℝ)^d ≤ energy D s y := by
  rw [energy_eq, one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hy)

/-- Negation gives a bijection of the retained displacements. -/
def opposite (s : ℝ) (d : ℕ) : moves L s d ≃ moves L s d :=
  (Equiv.neg L).subtypeEquiv (fun z => (neg_mem_moves_iff L z).symm)

theorem opposite_val (z : moves L s d) : (opposite L s d z).val = -z.val := rfl

variable [InnerProductSpace ℝ E]

theorem weight_two_smul (s : ℝ) (z : E) :
    weight s ((2 : ℝ) • z) = weight (s / 2) z := by
  rw [weight, weight, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-- The two orientations have equal total energy on this particular set. -/
theorem reflected_sum (D s : ℝ) (d : ℕ) (y : E) :
    (∑' z : moves L s d, energy D s (y - (2 : ℝ) • (z.val : E))) =
      ∑' z : moves L s d, energy D s (y + (2 : ℝ) • (z.val : E)) := by
  simpa only [opposite_val, AddSubgroup.coe_neg, smul_neg, sub_eq_add_neg] using
    (opposite L s d).tsum_eq (fun z => energy D s (y + (2 : ℝ) • (z.val : E)))

variable [FiniteDimensional ℝ E] [DiscreteTopology L]

/-- The offset used throughout is attained on the full translate. -/
theorem minimum_isLeast (x : E) :
    IsLeast (Set.range fun m : L => ‖x + m‖^2) (offset L x) := by
  refine ⟨Discrete.attained L x, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact offset_le L x m

/-- The whole parity class is summable, before restricting to any cutoff. -/
theorem parity_summable (hs : 0 < s) (D : ℝ) (y : E) :
    Summable fun z : L => energy D s (y + (2 : ℝ) • (z : E)) := by
  simpa only [AddSubgroup.coe_zero, add_zero] using
    bucket_summable (Discrete.converges L hs y D) 0

/-- A symmetric restriction preserves the centered Gaussian lower bound. -/
theorem paired_lower (hs : 0 < s) (D : ℝ) (d : ℕ) (y : E) :
    energy D s y * (∑' z : moves L s d, weight (s / 2) (z.val : E)) ≤
      ∑' z : moves L s d, energy D s (y + (2 : ℝ) • (z.val : E)) := by
  let f (z : moves L s d) := energy D s (y + (2 : ℝ) • (z.val : E))
  let g (z : moves L s d) := energy D s (y - (2 : ℝ) • (z.val : E))
  let w (z : moves L s d) := weight (s / 2) (z.val : E)
  have hf : Summable f := (parity_summable L hs D y).subtype _
  have hg : Summable g := by
    refine ((opposite L s d).summable_iff.mpr hf).congr ?_
    intro z
    simp only [f, g, Function.comp_apply, opposite_val, AddSubgroup.coe_neg, smul_neg,
      sub_eq_add_neg]
  have hw : Summable w := by
    have h : Summable fun z : L => weight (s / 2) (z : E) :=
      GaussianMass.finite_mass L (half_pos hs)
    exact h.subtype _
  have pair (z : moves L s d) : 2 * energy D s y * w z ≤ f z + g z := by
    simpa only [weight_two_smul] using opposite_pair D s y ((2 : ℝ) • (z.val : E))
  have le := (hw.mul_left (2 * energy D s y)).tsum_le_tsum pair (hf.add hg)
  have eq : (∑' z, g z) = ∑' z, f z := reflected_sum L D s d y
  rw [tsum_mul_left, hf.tsum_add hg, eq] at le
  change energy D s y * (∑' z, w z) ≤ ∑' z, f z
  linarith only [le]

/-- The full comparison retains a factor three of slack in the root bound. -/
theorem strong_lower (hs : 0 < s) (hd : 1 ≤ d)
    (hr : mass (L : Set E) s / mass (L : Set E) (s / 2) ≤ ((2 : ℝ)^d)^17)
    (hy : excess D s y ≤ d) :
    3 * (mass (L : Set E) (s / 2) / (4 * (2 : ℝ)^d)) ≤
      ∑' z : moves L s d, energy D s (y + (2 : ℝ) • (z.val : E)) := by
  refine (retained_comparison L hs hd hr).trans (le_trans ?_ (paired_lower L hs D d y))
  rw [tsum_div_const, div_eq_inv_mul]
  have he := energy_lower hy
  rw [one_div] at he
  exact mul_le_mul_of_nonneg_right he (tsum_nonneg fun _ => (weight_pos ..).le)

/-- The root neighborhood estimate, with the true minimum of x + L and
the target written as x + m. -/
theorem neighborhood_lower (hs : 0 < s) (hd : 1 ≤ d)
    (hr : mass (L : Set E) s / mass (L : Set E) (s / 2) ≤ ((2 : ℝ)^d)^17)
    (x : E) (m : L)
    (hy : (Real.pi / Real.log 2) * (‖x + m‖^2 - offset L x) / s^2 ≤ d) :
    mass (L : Set E) (s / 2) / (4 * (2 : ℝ)^d) ≤
      ∑' z : moves L s d, energy (offset L x) s (x + m + (2 : ℝ) • (z.val : E)) := by
  have hp := mass_pos (GaussianMass.finite_mass L (half_pos hs))
  exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 3)).trans
    (strong_lower L hs hd hr (D := offset L x) (y := x + m) hy)

end CVPRelease.Neighborhood
