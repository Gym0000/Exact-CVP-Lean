import CVP.ParityMassDiscrete
import CVP.GaussianGrowth
import CVP.GaussianRatio
import Mathlib

/-!
# Projected Gaussian suffix tables

The cutoff is measured from the minimum of the entire translate. Every lattice
point at the cutoff is retained. The width used to count these points may be
chosen independently of the width used for sampling.
-/

noncomputable section
namespace CVPRelease.Projected

open CVP.RankGap CVP.ParityMass
open CVP.ParityMass.Discrete (rank)

variable {E : Type*} [NormedAddCommGroup E] (K : AddSubgroup E) (x : E)
    {q W s : ℝ}

/-- Gaussian weight relative to a closest point of the translate. -/
def w (q : ℝ) (z : K) : ℝ := energy (offset K x) q (x + (z : E))

theorem w_pos (q : ℝ) (z : K) : 0 < w K x q z := energy_pos ..

/-- A point in the window has a uniform lower weight at any comparison width. -/
theorem le_w_of_le_cutoff (s : ℝ) {z : K}
    (hz : ‖x + (z : E)‖ ^ 2 ≤ offset K x + W * q ^ 2) :
    Real.exp (-(Real.pi * W * q ^ 2 / s ^ 2)) ≤ w K x s z := by
  rw [w, energy, Real.exp_le_exp, ← neg_div, mul_assoc Real.pi, ← neg_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left (by linarith only [hz]) (neg_nonpos.mpr Real.pi_pos.le))
    (sq_nonneg _)

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology K]

theorem summable_w (hq : 0 < q) : Summable (w K x q) :=
  Discrete.converges K hq x (offset K x)

theorem tsum_w_pos (hq : 0 < q) : 0 < ∑' z, w K x q z :=
  (summable_w K x hq).tsum_pos (fun z => (w_pos K x q z).le) 0 (w_pos K x q 0)

/-- At width one the weights tend to zero off finite sets, while the window
has a strictly positive lower weight. This works even for a zero radius. -/
theorem window_finite (q W : ℝ) :
    {z : K | ‖x + (z : E)‖ ^ 2 ≤ offset K x + W * q ^ 2}.Finite := by
  have small := (summable_w K x zero_lt_one).tendsto_cofinite_zero.eventually
    (gt_mem_nhds (Real.exp_pos (-(Real.pi * W * q ^ 2 / 1 ^ 2))))
  exact (Filter.mem_cofinite.mp small).subset fun z hz h =>
    not_le.mpr h (le_w_of_le_cutoff K x 1 (z := z) (q := q) (W := W) hz)

/-- The complete suffix table, with one entry for each qualifying point. -/
def A (q W : ℝ) : Finset K := (window_finite K x q W).toFinset

@[simp] theorem mem_A (q W : ℝ) (z : K) :
    z ∈ A K x q W ↔ ‖x + (z : E)‖ ^ 2 ≤ offset K x + W * q ^ 2 :=
  (window_finite K x q W).mem_toFinset

theorem coe_A (q W : ℝ) :
    (A K x q W : Set K) = {z : K | ‖x + (z : E)‖ ^ 2 ≤ offset K x + W * q ^ 2} :=
  (window_finite K x q W).coe_toFinset

/-- At zero tolerance the table contains exactly all closest points. -/
theorem mem_A_zero (q : ℝ) (z : K) :
    z ∈ A K x q 0 ↔ ‖x + (z : E)‖ ^ 2 = offset K x := by
  rw [mem_A, zero_mul, add_zero]
  exact ⟨fun h => le_antisymm h (offset_le K x z), Eq.le⟩

theorem exists_mem_A_weight_one (q : ℝ) (hW : 0 ≤ W) :
    ∃ z ∈ A K x q W, w K x q z = 1 := by
  obtain ⟨z, hz⟩ := Discrete.attained K x
  refine ⟨z, (mem_A K x q W z).mpr ?_, ?_⟩
  · rw [hz]
    exact le_add_of_nonneg_right (mul_nonneg hW (sq_nonneg q))
  · simp [w, energy, hz]

theorem A_nonempty (q : ℝ) (hW : 0 ≤ W) : (A K x q W).Nonempty := by
  obtain ⟨z, hz, _⟩ := exists_mem_A_weight_one K x q hW
  exact ⟨z, hz⟩

theorem window_nonempty (q : ℝ) (hW : 0 ≤ W) :
    {z : K | ‖x + (z : E)‖ ^ 2 ≤ offset K x + W * q ^ 2}.Nonempty := by
  rw [← coe_A, Finset.coe_nonempty]
  exact A_nonempty K x q hW

theorem one_le_sum_A (q : ℝ) (hW : 0 ≤ W) : 1 ≤ ∑ z ∈ A K x q W, w K x q z := by
  obtain ⟨z, hz, hw⟩ := exists_mem_A_weight_one K x q hW
  exact hw.symm.trans_le (Finset.single_le_sum (fun i _ => (w_pos K x q i).le) hz)

theorem sum_A_pos (q : ℝ) (hW : 0 ≤ W) : 0 < ∑ z ∈ A K x q W, w K x q z :=
  zero_lt_one.trans_le (one_le_sum_A K x q hW)

/-- The retained finite sum and the omitted series exactly partition the
original normalizing constant. -/
theorem sum_A_add_omitted (hq : 0 < q) (W : ℝ) :
    (∑ z ∈ A K x q W, w K x q z) +
      (∑' z, (A K x q W : Set K)ᶜ.indicator (w K x q) z) = ∑' z, w K x q z := by
  rw [← tsum_subtype]
  exact (summable_w K x hq).sum_add_tsum_compl

/-- The total variation distance from the full law to the renormalized
table is exactly the omitted fraction. The series includes all indices in
`K`, extending the law on the table by zero outside it. -/
theorem hasSum_tv (hq : 0 < q) (hW : 0 ≤ W) :
    HasSum (fun z : K =>
      |(A K x q W : Set K).indicator (w K x q) z / (∑ i ∈ A K x q W, w K x q i) -
        w K x q z / (∑' i, w K x q i)| / 2)
      ((∑' z, (A K x q W : Set K)ᶜ.indicator (w K x q) z) / (∑' z, w K x q z)) := by
  let T := A K x q W
  let a := ∑ z ∈ T, w K x q z
  let b := ∑' z, w K x q z
  let c := ∑' z, (T : Set K)ᶜ.indicator (w K x q) z
  have ha : 0 < a := sum_A_pos K x q hW
  have hb : 0 < b := tsum_w_pos K x hq
  have sm := summable_w K x hq
  have hab : a ≤ b := sm.sum_le_tsum T (fun z _ => (w_pos K x q z).le)
  have inside : HasSum ((T : Set K).indicator (w K x q)) a := by
    rw [show a = _ from sum_eq_tsum_indicator (w K x q) T]
    exact (sm.indicator _).hasSum
  have outside : HasSum ((T : Set K)ᶜ.indicator (w K x q)) c := (sm.indicator _).hasSum
  have split : a + c = b := sum_A_add_omitted K x hq W
  have total : (a / a - a / b + c / b) / 2 = c / b := by
    have norm : a / b + c / b = 1 := by rw [← add_div, split, div_self hb.ne']
    rw [div_self ha.ne']
    linarith only [norm]
  change HasSum (fun z => |(T : Set K).indicator (w K x q) z / a - w K x q z / b| / 2) (c / b)
  rw [← total]
  refine ((((inside.div_const a).sub (inside.div_const b)).add
    (outside.div_const b)).div_const 2).congr_fun fun z => ?_
  by_cases hz : z ∈ (T : Set K)
  · have h : w K x q z / b ≤ w K x q z / a :=
      div_le_div_of_nonneg_left (w_pos ..).le ha hab
    rw [Set.indicator_of_mem hz, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz),
      zero_div, add_zero, abs_of_nonneg (sub_nonneg.mpr h)]
  · simp only [Set.indicator_of_notMem hz, Set.indicator_of_mem (Set.mem_compl hz),
      zero_div, sub_self, zero_add, zero_sub, abs_neg,
      abs_of_nonneg (div_nonneg (w_pos K x q z).le hb.le)]

/-- At the widened scale, each parity class costs at most the centered
mass at the *original* scale. All classes use the same original offset. -/
theorem wide_relative_le (hq : 0 < q) :
    relative K x (offset K x) (Real.sqrt 2 * q) ≤
      (2 : ℝ) ^ rank K * mass (K : Set E) q := by
  rw [parity_partition (Discrete.representatives K)
    (Discrete.converges K (by positivity) x _)]
  calc
    _ ≤ ∑ _i : Discrete.Tag K, mass (K : Set E) q := by
      refine Finset.sum_le_sum fun i _ => Discrete.class_upper K hq _ _ ?_
      intro z
      simpa only [AddSubgroup.coe_add, add_assoc] using
        offset_le K x (Discrete.representative K i + z)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Discrete.card_tags, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]

/-- Outside the closed window, one of the two equal factors at the wider
scale pays the full exponential penalty. -/
theorem omitted_term_le (hq : 0 < q) (W : ℝ) (z : K) :
    (A K x q W : Set K)ᶜ.indicator (w K x q) z ≤
      Real.exp (-Real.pi * W / 2) * w K x (Real.sqrt 2 * q) z := by
  by_cases hz : z ∈ (A K x q W : Set K)ᶜ
  · rw [Set.indicator_of_mem hz, w, w, split_energy _ q, sq]
    apply mul_le_mul_of_nonneg_right _ (energy_pos ..).le
    rw [Set.mem_compl_iff, Finset.mem_coe, mem_A, not_le] at hz
    have gap : W * q ^ 2 ≤ ‖x + (z : E)‖ ^ 2 - offset K x := by linarith only [hz]
    rw [energy, Real.exp_le_exp, mul_pow, Real.sq_sqrt (by norm_num)]
    calc
      _ ≤ -Real.pi * (W * q ^ 2) / (2 * q ^ 2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonpos_left gap (neg_nonpos.mpr Real.pi_pos.le)) (by positivity)
      _ = _ := by field_simp
  · rw [Set.indicator_of_notMem hz]
    exact mul_nonneg (Real.exp_pos _).le (w_pos ..).le

/-- Unnormalized omitted mass compared to the centered Gaussian at width `q`. -/
theorem omitted_le_mass (hq : 0 < q) (W : ℝ) :
    (∑' z, (A K x q W : Set K)ᶜ.indicator (w K x q) z) ≤
      (2 : ℝ) ^ rank K * Real.exp (-Real.pi * W / 2) * mass (K : Set E) q := by
  have sm := summable_w K x (by positivity : 0 < Real.sqrt 2 * q)
  have h := ((summable_w K x hq).indicator _).tsum_le_tsum
    (omitted_term_le K x hq W) (sm.mul_left _)
  rw [tsum_mul_left] at h
  refine h.trans ?_
  rw [mul_comm ((2 : ℝ) ^ rank K), mul_assoc]
  exact mul_le_mul_of_nonneg_left (wide_relative_le K x hq) (Real.exp_pos _).le

/-- Fraction of the full shifted Gaussian discarded by the suffix table. -/
theorem omitted_fraction_le (hq : 0 < q) (W : ℝ) :
    (∑' z, (A K x q W : Set K)ᶜ.indicator (w K x q) z) / (∑' z, w K x q z) ≤
      (2 : ℝ) ^ rank K * Real.exp (-Real.pi * W / 2) := by
  rw [div_le_iff₀ (tsum_w_pos K x hq)]
  refine (omitted_le_mass K x hq W).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact relative_lower (Discrete.converges K hq x _) (Discrete.attained K x)

/-- Count all entries by their minimum contribution at an independent
comparison width `s`. The centered mass refers to that same width. -/
theorem card_A_le (q W : ℝ) (hs : 0 < s) :
    ((A K x q W).card : ℝ) ≤
      (2 : ℝ) ^ rank K * mass (K : Set E) s * Real.exp (Real.pi * W * q ^ 2 / s ^ 2) := by
  have hsum := Finset.sum_le_sum (s := A K x q W) fun z hz =>
    le_w_of_le_cutoff K x s ((mem_A K x q W z).mp hz)
  have htotal : (∑' z, w K x s z) ≤ (2 : ℝ) ^ rank K * mass (K : Set E) s := by
    have h := (Discrete.parity K hs x).2
    rw [ratio, normalized, div_le_iff₀ (mass_pos (CVP.GaussianMass.finite_mass K hs))] at h
    exact h
  have h := (hsum.trans ((summable_w K x hs).sum_le_tsum _
    (fun z _ => (w_pos K x s z).le))).trans htotal
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)] at h
  exact h

/-- Under the scale separation, the cost of the cubic window at the
comparison width is at most a factor of two. The scale `N` may be real. -/
theorem card_A_cubic {n : ℕ} {N : ℝ} (hq : 0 < q) (hn : 4 ≤ n)
    (hN : 2 * (n : ℝ) ≤ N) (hs : q * N ^ 2 ≤ s) :
    ((A K x q ((n : ℝ) ^ 3)).card : ℝ) ≤
      (2 : ℝ) ^ (rank K + 1) * mass (K : Set E) s := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith only [hn']
  have scale : q * (2 * (n : ℝ)) ^ 2 ≤ s :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN 2) hq.le).trans hs
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) scale
  have factor : Real.exp (Real.pi * (n : ℝ) ^ 3 * q ^ 2 / s ^ 2) ≤ 2 := by
    have hpi : Real.pi ≤ 8 * (n : ℝ) := by linarith only [Real.pi_lt_four, hn']
    have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
      linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.le_log_iff_exp_le (by norm_num), div_le_iff₀ (by positivity)]
    calc
      _ ≤ 8 * (n : ℝ) * (n : ℝ) ^ 3 * q ^ 2 := by gcongr
      _ = 1 / 2 * (q * (2 * (n : ℝ)) ^ 2) ^ 2 := by ring
      _ ≤ 1 / 2 * s ^ 2 := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hlog (sq_nonneg s)
  have hm := mass_pos (CVP.GaussianMass.finite_mass K hs0)
  refine (card_A_le K x q _ hs0).trans ?_
  rw [pow_succ (2 : ℝ) (rank K), mul_right_comm _ 2]
  exact mul_le_mul_of_nonneg_left factor (by positivity)

/-- The parity factor and the requested dyadic decay together fit inside
the half-exponent Gaussian penalty at a cubic cutoff. -/
theorem cubic_tail_factor_le {r n : ℕ} (hn : 4 ≤ n) (hr : r ≤ n) :
    (2 : ℝ) ^ r * Real.exp (-Real.pi * (n : ℝ) ^ 3 / 2) ≤
      (2 : ℝ) ^ (-((n : ℝ) ^ 3)) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (r : ℝ) ≤ n := by exact_mod_cast hr
  have hlog : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsq : (2 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn']
  have hn3 : 2 * (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg n)
  have h3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
    Real.rpow_def_of_pos (by norm_num), ← Real.exp_add, Real.exp_le_exp]
  linarith only [hr', hn3, mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) r),
    mul_le_mul_of_nonneg_right hlog h3, mul_le_mul_of_nonneg_right Real.pi_gt_three.le h3]

/-- The loss bound is independent of the comparison width and the scale. -/
theorem omitted_fraction_cubic {n : ℕ} (hq : 0 < q) (hn : 4 ≤ n) (hr : rank K ≤ n) :
    (∑' z, (A K x q ((n : ℝ) ^ 3) : Set K)ᶜ.indicator (w K x q) z) /
      (∑' z, w K x q z) ≤ (2 : ℝ) ^ (-((n : ℝ) ^ 3)) :=
  (omitted_fraction_le K x hq _).trans (cubic_tail_factor_le hn hr)

/-- Joint bounds for a natural scale `N`. Positivity of the comparison width
follows from the scale conditions. No spanning or shortest-vector input is needed. -/
theorem cubic_bounds {n N : ℕ} (hq : 0 < q) (hn : 4 ≤ n) (hr : rank K ≤ n)
    (hN : 2 * n ≤ N) (hs : q * (N : ℝ) ^ 2 ≤ s) :
    (A K x q ((n : ℝ) ^ 3)).Nonempty ∧
    0 < (∑ z ∈ A K x q ((n : ℝ) ^ 3), w K x q z) ∧
    ((A K x q ((n : ℝ) ^ 3)).card : ℝ) ≤ (2 : ℝ) ^ (rank K + 1) * mass (K : Set E) s ∧
    (∑' z, (A K x q ((n : ℝ) ^ 3) : Set K)ᶜ.indicator (w K x q) z) /
      (∑' z, w K x q z) ≤ (2 : ℝ) ^ (-((n : ℝ) ^ 3)) :=
  ⟨A_nonempty K x q (by positivity), sum_A_pos K x q (by positivity),
    card_A_cubic K x hq hn (N := N) (by exact_mod_cast hN) hs,
    omitted_fraction_cubic K x hq hn hr⟩

end CVPRelease.Projected
