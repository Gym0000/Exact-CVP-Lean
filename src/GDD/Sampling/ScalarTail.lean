module

public import GDD.Sampling.ScalarWeights
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Absolute-constant band and acceptance estimates for scalar rejection -/

public section

noncomputable section

open scoped Real

namespace GDD.Sampling

/-- The window retains at least `b` times `exp (-4π)` of relative weight.
The estimate covers widths below one, where the modal weight alone suffices. -/
theorem scalarWindowMass_lower (d : ScalarDomain) {q : ℚ} (hq : 0 < q) {b T : ℕ}
    (hb : 0 < b) (hT : 0 < T)
    (hwide : (b : ℝ) < 2 * max 1 (√(q : ℝ))) :
    (b : ℝ) * Real.exp (-4 * π) ≤ scalarRelativeMass d q (scalarWindow d b T) := by
  classical
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hr : (b : ℝ) ≤ (scalarRadius b T : ℝ) := by
    rw [scalarRadius_eq]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (sub_nonneg.mpr hT')]
  let k (j : ℕ) : ℤ := d.mode + j
  have hk_inj : Function.Injective k := fun i j h ↦ by dsimp [k] at h; omega
  have hdist {j : ℕ} (hj : j < b) :
      |(k j : ℝ) - (d.center : ℝ)| ≤ (b : ℝ) := by
    have hj' : (j : ℝ) + 1 ≤ b := by exact_mod_cast hj
    calc
      _ = |((d.mode : ℝ) - (d.center : ℝ)) + (j : ℝ)| := by
        dsimp [k]
        push_cast
        ring_nf
      _ ≤ |(d.mode : ℝ) - (d.center : ℝ)| + |(j : ℝ)| := abs_add_le _ _
      _ ≤ (b : ℝ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
        linarith [d.mode_distance_le_one]
  have hmem {j : ℕ} (hj : j < b) : k j ∈ scalarWindow d b T :=
    (mem_scalarWindow_iff d b T (k j)).mpr ⟨d.mode_add_nat_legal j, (hdist hj).trans hr⟩
  have hweight {j : ℕ} (hj : j < b) : Real.exp (-4 * π) ≤ scalarRelativeWeight d q (k j) := by
    by_cases hs : 1 ≤ √(q : ℝ)
    · rw [max_eq_right hs] at hwide
      have hd := pow_le_pow_left₀ (abs_nonneg _) ((hdist hj).trans hwide.le) 2
      rw [sq_abs, mul_pow, Real.sq_sqrt hq'.le] at hd
      have he : (scalarRelativeExponent d q (k j) : ℝ) ≤ 4 := by
        rw [scalarRelativeExponent_cast, div_le_iff₀ hq']
        nlinarith [sq_nonneg ((d.mode : ℝ) - (d.center : ℝ))]
      rw [scalarRelativeWeight_eq, Real.exp_le_exp]
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr he)]
    · rw [max_eq_left (le_of_not_ge hs)] at hwide
      have hsmall : b < 2 := by exact_mod_cast (show (b : ℝ) < 2 by linarith)
      have hj0 : j = 0 := by omega
      subst j
      simpa [k] using (show Real.exp (-4 * π) ≤ 1 from
        Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos]))
  rw [scalarRelativeMass_eq]
  let f := (scalarWindow d b T).indicator (scalarRelativeWeight d q)
  have hsum : Summable f := (summable_scalarRelativeWeight d hq).indicator _
  calc
    _ = ∑ _j ∈ Finset.range b, Real.exp (-4 * π) := by simp [nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range b, f (k j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      exact (hweight hj').trans_eq (Set.indicator_of_mem (hmem hj') _).symm
    _ = ∑ x ∈ (Finset.range b).image k, f x := (Finset.sum_image hk_inj.injOn).symm
    _ ≤ ∑' x, f x := hsum.sum_le_tsum _
      (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ (scalarRelativeWeight_pos d q _).le) _)

private def bandWeight (b T m : ℕ) : ℝ :=
  if scalarRadius b T ≤ m then (1 / 2 : ℝ) ^ (m / b + 4) else 0

private theorem bandWeight_nonneg (b T m : ℕ) : 0 ≤ bandWeight b T m := by
  unfold bandWeight
  split <;> positivity

private theorem bandWeight_sum {b T : ℕ} (hb : 0 < b) :
    Summable (bandWeight b T) ∧
      (∑' m, bandWeight b T m) = (b : ℝ) * (2 * (1 / 2 : ℝ) ^ (4 * T + 4)) := by
  let r : ℝ := 1 / 2
  have hr₀ : 0 ≤ r := by norm_num [r]
  have hr₁ : r < 1 := by norm_num [r]
  let u (j : ℕ) := if 4 * T ≤ j then r ^ (j + 4) else 0
  have hbase : Summable (fun j : ℕ ↦ r ^ (j + 4)) :=
    ((summable_geometric_of_lt_one hr₀ hr₁).mul_right (r ^ 4)).congr (fun j ↦ (pow_add _ _ _).symm)
  have hu : Summable u :=
    (hbase.indicator {j | 4 * T ≤ j}).congr (fun j ↦ by
      by_cases hj : 4 * T ≤ j <;> simp [u, hj])
  have hcut : (∑ j ∈ Finset.range (4 * T), u j) = 0 :=
    Finset.sum_eq_zero (fun j hj ↦ by simp [u, not_le_of_gt (Finset.mem_range.mp hj)])
  have hus : (∑' j, u j) = 2 * r ^ (4 * T + 4) := by
    rw [← hu.sum_add_tsum_nat_add (4 * T), hcut, zero_add]
    have hterm (j : ℕ) : u (j + 4 * T) = r ^ (4 * T + 4) * r ^ j := by
      simp only [u, show 4 * T ≤ j + 4 * T by omega, ite_true]
      rw [show j + 4 * T + 4 = (4 * T + 4) + j by omega, pow_add]
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁]
    have hr : (1 - r)⁻¹ = 2 := by norm_num [r]
    rw [hr, mul_comm]
  let _ : NeZero b := ⟨hb.ne'⟩
  let e := Nat.divModEquiv b
  let g (p : ℕ × Fin b) := u p.1
  have hrow (j : ℕ) : (∑' t : Fin b, g (j, t)) = (b : ℝ) * u j := by
    simp [g, tsum_fintype, nsmul_eq_mul]
  have hg : Summable g := (summable_prod_of_nonneg (f := g) (fun p ↦ by
    change 0 ≤ u p.1
    dsimp only [u]
    split <;> positivity)).mpr
    ⟨fun j ↦ (hasSum_fintype (fun t : Fin b ↦ g (j, t))).summable,
      (hu.mul_left (b : ℝ)).congr (fun j ↦ (hrow j).symm)⟩
  have hpoint (m : ℕ) : bandWeight b T m = g (e m) := by
    change bandWeight b T m = u (m / b)
    have he : scalarRadius b T ≤ m ↔ 4 * T ≤ m / b := by
      rw [scalarRadius_eq, Nat.le_div_iff_mul_le hb, mul_right_comm 4 b T]
    simp only [bandWeight, u, r, he]
  have hsum : Summable (bandWeight b T) :=
    (e.summable_iff.mpr hg).congr (fun m ↦ (hpoint m).symm)
  refine ⟨hsum, ?_⟩
  simp_rw [hpoint]
  rw [e.tsum_eq, hg.tsum_prod]
  simp_rw [hrow, tsum_mul_left, hus]
  rfl

private theorem tailPoint_le_band (d : ScalarDomain) {q : ℚ} (hq : 0 < q) {b T m : ℕ}
    (hb : 0 < b) (hT : 0 < T) (hwide : max 1 (√(q : ℝ)) ≤ (b : ℝ))
    (k : ℤ) (hm : (m : ℝ) ≤ |(k : ℝ) - (d.center : ℝ)|)
    (hm' : |(k : ℝ) - (d.center : ℝ)| ≤ (m : ℝ) + 1) :
    (({j | d.legal j} : Set ℤ) \ scalarWindow d b T).indicator (scalarRelativeWeight d q) k ≤
      Real.exp (-4 * π) * bandWeight b T m := by
  let A := ({j | d.legal j} : Set ℤ) \ scalarWindow d b T
  change A.indicator _ k ≤ _
  by_cases hk : k ∈ A
  · rw [Set.indicator_of_mem hk]
    have hd : (scalarRadius b T : ℝ) < |(k : ℝ) - (d.center : ℝ)| := by
      by_contra! hn
      exact hk.2 ((mem_scalarWindow_iff d b T k).mpr ⟨hk.1, hn⟩)
    have hmR : scalarRadius b T ≤ m := by
      have hh : (scalarRadius b T : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; exact hd.trans_le hm'
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hh)
    simp only [bandWeight, hmR, ite_true]
    let j := m / b
    change scalarRelativeWeight d q k ≤ Real.exp (-4 * π) * (1 / 2 : ℝ) ^ (j + 4)
    have hj : 4 * T ≤ j := by
      apply (Nat.le_div_iff_mul_le hb).mpr
      simpa only [scalarRadius_eq, mul_right_comm 4 T b] using hmR
    have hj₄ : (4 : ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
    have hjm : (j : ℝ) * (b : ℝ) ≤ m := by exact_mod_cast Nat.div_mul_le_self m b
    have hd₂ := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hjm.trans hm) 2
    rw [sq_abs, mul_pow] at hd₂
    have hmode := pow_le_pow_left₀ (abs_nonneg _) d.mode_distance_le_one 2
    rw [sq_abs, one_pow] at hmode
    have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hqle := pow_le_pow_left₀ (Real.sqrt_nonneg (q : ℝ)) ((le_max_right _ _).trans hwide) 2
    rw [Real.sq_sqrt hq'.le] at hqle
    have hb₁ : (1 : ℝ) ≤ b := (le_max_left _ _).trans hwide
    have hbsq : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hb₁ 2
    have hjpos : 0 ≤ (j : ℝ) ^ 2 - 1 := by nlinarith
    have he : (j : ℝ) ^ 2 - 1 ≤ (scalarRelativeExponent d q k : ℝ) := by
      rw [scalarRelativeExponent_cast, le_div_iff₀ hq']
      have hmul := mul_le_mul_of_nonneg_left hqle hjpos
      nlinarith
    have hpi : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
    have hjexp : (j : ℝ) + 4 ≤ π * ((j : ℝ) ^ 2 - 5) := by
      have hnonneg : 0 ≤ (j : ℝ) ^ 2 - 5 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hpi hnonneg
      nlinarith [sq_nonneg ((j : ℝ) - 4)]
    have hhalf : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    calc
      _ ≤ Real.exp (-4 * π - ((j : ℝ) + 4)) := by
        rw [scalarRelativeWeight_eq, Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_left he Real.pi_pos.le]
      _ = Real.exp (-4 * π) * (Real.exp (-1)) ^ (j + 4) := by
        rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hhalf _) (Real.exp_pos _).le
  · rw [Set.indicator_of_notMem hk]
    exact mul_nonneg (Real.exp_pos _).le (bandWeight_nonneg b T m)

/-- The relative discarded mass is at most `2⁻ᵀ` times the retained mass.
The proof groups each side of the center into bands of `b` consecutive integers. -/
theorem scalarTail_relative_le (d : ScalarDomain) {q : ℚ} (hq : 0 < q) {b T : ℕ}
    (hb : 0 < b) (hT : 0 < T) (hwide : max 1 (√(q : ℝ)) ≤ (b : ℝ))
    (hsmall : (b : ℝ) < 2 * max 1 (√(q : ℝ))) :
    scalarRelativeMass d q ({k | d.legal k} \ scalarWindow d b T) /
      scalarRelativeMass d q (scalarWindow d b T) ≤ (1 / 2 : ℝ) ^ T := by
  let f := (({k | d.legal k} : Set ℤ) \ scalarWindow d b T).indicator (scalarRelativeWeight d q)
  have hsf : Summable f := (summable_scalarRelativeWeight d hq).indicator _
  let a : ℤ := ⌊d.center⌋
  have ha : (a : ℝ) ≤ (d.center : ℝ) := by exact_mod_cast Int.floor_le d.center
  have ha' : (d.center : ℝ) < (a : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one d.center
  let e : ℕ ⊕ ℕ ≃ ℤ := Equiv.intEquivNatSumNat.symm.trans (Equiv.addRight (a + 1))
  have hpos (m : ℕ) : f (e (Sum.inl m)) ≤ Real.exp (-4 * π) * bandWeight b T m := by
    have he : (e (Sum.inl m) : ℝ) = (m : ℝ) + (a : ℝ) + 1 := by
      change (((m : ℤ) + (a + 1) : ℤ) : ℝ) = _
      push_cast
      ring
    apply tailPoint_le_band d hq hb hT hwide
    · rw [he, abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])]
      linarith
    · rw [he, abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])]
      linarith
  have hneg (m : ℕ) : f (e (Sum.inr m)) ≤ Real.exp (-4 * π) * bandWeight b T m := by
    have he : (e (Sum.inr m) : ℝ) = (a : ℝ) - (m : ℝ) := by
      change ((Int.negSucc m + (a + 1) : ℤ) : ℝ) = _
      rw [Int.cast_add, Int.cast_negSucc]
      push_cast
      ring
    apply tailPoint_le_band d hq hb hT hwide
    · rw [he, abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) m])]
      linarith
    · rw [he, abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) m])]
      linarith
  obtain ⟨hband, hbandSum⟩ := bandWeight_sum (T := T) hb
  have hS₁ := (hsf.comp_injective e.injective).comp_injective Sum.inl_injective
  have hS₂ := (hsf.comp_injective e.injective).comp_injective Sum.inr_injective
  have hUpper :
      (∑' k, f k) ≤ 4 * ((b : ℝ) * Real.exp (-4 * π)) * (1 / 2 : ℝ) ^ (4 * T + 4) := by
    rw [← e.tsum_eq]
    change (∑' y : ℕ ⊕ ℕ, (f ∘ e) y) ≤ _
    rw [hS₁.tsum_sum hS₂]
    refine (add_le_add (hS₁.tsum_le_tsum hpos (hband.mul_left _))
      (hS₂.tsum_le_tsum hneg (hband.mul_left _))).trans_eq ?_
    rw [tsum_mul_left, hbandSum]
    ring
  have hWin := scalarWindowMass_lower d hq hb hT hsmall
  have hZ := scalarRelativeMass_pos d hq (scalarWindow_nonempty d hb hT)
  rw [div_le_iff₀ hZ, scalarRelativeMass_eq]
  change (∑' k, f k) ≤ _
  refine hUpper.trans ?_
  have hp : 4 * (1 / 2 : ℝ) ^ (4 * T + 4) ≤ (1 / 2 : ℝ) ^ T := by
    rw [pow_add]
    norm_num
    have hpow : (1 / 2 : ℝ) ^ (4 * T) ≤ (1 / 2 : ℝ) ^ T :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (4 * T)]
  calc
    _ = (4 * (1 / 2 : ℝ) ^ (4 * T + 4)) * ((b : ℝ) * Real.exp (-4 * π)) := by ring
    _ ≤ _ := mul_le_mul hp hWin (by positivity) (by positivity)

end GDD.Sampling
