module

public import GDD.External.BDGL.QR

/-! # Norm and Gram–Schmidt estimates for the finite descriptor -/

public section

namespace GDD.FiniteCode

open GDD.Sphere GDD.External.BDGL InnerProductSpace
open scoped RealInnerProductSpace

/-- Coordinate errors bounded by `h) give Euclidean error at most `d * h`. -/
theorem norm_le_dim_mul_of_abs_le {d : ℕ} {v : Space d} {h : ℝ}
    (hv : ∀ i, |v i| ≤ h) : ‖v‖ ≤ (d : ℝ) * h := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have he : ∑ i, v i • e i = v := by
    rw [e.sum_repr_symm]
    rfl
  calc
    ‖v‖ = ‖∑ i, v i • e i‖ := congrArg norm he.symm
    _ ≤ ∑ i, ‖v i • e i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, h := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [norm_smul, e.orthonormal.norm_eq_one i, mul_one, Real.norm_eq_abs] using hv i
    _ = (d : ℝ) * h := by simp

/-- Normalization, with the usual Lean default at the origin. -/
@[expose] noncomputable def unitize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : E := ‖v‖⁻¹ • v

/-- The normalization perturbation bound with the ideal norm in the denominator. -/
theorem unitize_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w v : E} (hw : w ≠ 0) (hv : v ≠ 0) :
    ‖unitize w - unitize v‖ ≤ 2 * ‖w - v‖ / ‖v‖ := by
  have hw' := norm_pos_iff.mpr hw
  have hv' := norm_pos_iff.mpr hv
  have hsplit : unitize w - unitize v =
      ‖v‖⁻¹ • (w - v) + (‖w‖⁻¹ - ‖v‖⁻¹) • w := by
    simp only [unitize, smul_sub, sub_smul]
    abel
  have hfrac : |‖w‖⁻¹ - ‖v‖⁻¹| * ‖w‖ = |‖v‖ - ‖w‖| / ‖v‖ := by
    rw [show ‖w‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖w‖) / (‖v‖ * ‖w‖) by field_simp,
      abs_div, abs_of_nonneg (mul_nonneg hv'.le hw'.le)]
    field_simp
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hv'.le), hfrac]
  have h := div_le_div_of_nonneg_right (abs_norm_sub_norm_le v w) hv'.le
  rw [norm_sub_rev, div_eq_inv_mul ‖w - v‖] at h
  rw [two_mul, add_div, div_eq_inv_mul ‖w - v‖]
  linarith

/-- The residual computed by subtracting the rank-one terms of prior columns. -/
@[expose] noncomputable def qrResidual {d : ℕ} (g q : GaussianMatrix d) (j : Fin d) : Space d :=
  g j - ∑ i ∈ Finset.Iio j, ⟪q i, g j⟫ • q i

/-- The rounded columns use the same recurrence as positive-diagonal Gram–Schmidt. -/
noncomputable def roundedColumns {d : ℕ} (round : Space d → Space d)
    (g : GaussianMatrix d) (j : Fin d) : Space d :=
  round (unitize (g j - ∑ i : Set.Iio j, ⟪roundedColumns round g i, g j⟫ • roundedColumns round g i))
termination_by j
decreasing_by exact i.property

theorem roundedColumns_eq {d : ℕ} (round : Space d → Space d) (g : GaussianMatrix d) (j : Fin d) :
    roundedColumns round g j = round (unitize (qrResidual g (roundedColumns round g) j)) := by
  unfold qrResidual
  rw [← Finset.sum_attach, Finset.attach_eq_univ]
  rw [roundedColumns]
  congr 3
  let e : Set.Iio j ≃ {i : Fin d // i ∈ Finset.Iio j} :=
    Equiv.subtypeEquivRight (fun i ↦ by simp only [Set.mem_Iio, Finset.mem_Iio])
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

/-- The computed residual formula agrees with the existing ideal QR on full-rank inputs. -/
theorem qrResidual_ideal {d : ℕ} (g : GaussianMatrix d) (j : Fin d) :
    qrResidual g (gramSchmidtNormed ℝ g) j = gramSchmidt ℝ g j := by
  rw [qrResidual, gramSchmidt_def]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Submodule.starProjection_singleton, gramSchmidtNormed, real_inner_smul_left, smul_smul]
  congr 1
  let a : ℝ := ‖gramSchmidt ℝ g i‖
  let b : ℝ := ⟪gramSchmidt ℝ g i, g j⟫
  change a⁻¹ * b * a⁻¹ = b / a ^ 2
  rw [div_eq_mul_inv, ← inv_pow]
  ring

private theorem projectionTerm_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y q p : E} (hq : ‖q‖ = 1) (hp : ‖p‖ ≤ 2) :
    ‖⟪p, y⟫ • p - ⟪q, x⟫ • q‖ ≤ 4 * ‖y - x‖ + 3 * ‖x‖ * ‖p - q‖ := by
  have he : ⟪p, y⟫ • p - ⟪q, x⟫ • q =
      (⟪p, y - x⟫ • p + ⟪p - q, x⟫ • p) + ⟪q, x⟫ • (p - q) := by
    simp only [inner_sub_left, inner_sub_right, smul_sub, sub_smul]
    abel
  rw [he]
  let A := ⟪p, y - x⟫ • p
  let B := ⟪p - q, x⟫ • p
  let C := ⟪q, x⟫ • (p - q)
  refine (show ‖(A + B) + C‖ ≤ (‖A‖ + ‖B‖) + ‖C‖ from
    (norm_add_le _ _).trans (add_le_add_left (norm_add_le A B) ‖C‖)).trans ?_
  dsimp only [A, B, C]
  simp only [norm_smul, Real.norm_eq_abs]
  have h₁ := abs_real_inner_le_norm p (y - x)
  have h₂ := abs_real_inner_le_norm (p - q) x
  have h₃ := abs_real_inner_le_norm q x
  rw [hq, one_mul] at h₃
  calc
    _ ≤ (‖p‖ * ‖y - x‖) * ‖p‖ + (‖p - q‖ * ‖x‖) * ‖p‖ + ‖x‖ * ‖p - q‖ := by
      gcongr
    _ ≤ (2 * ‖y - x‖) * 2 + (‖p - q‖ * ‖x‖) * 2 + ‖x‖ * ‖p - q‖ := by
      gcongr
    _ = _ := by ring

/-- Explicit recurrence factor from the positive-diagonal QR proof. -/
@[expose] noncomputable def qrFactor (d : ℕ) (K ζ : ℝ) : ℝ := 32 * (d : ℝ) * (1 + K) / ζ

private theorem qrResidual_error {d : ℕ} {g gt q qt : GaussianMatrix d} {u K E : ℝ}
    (j : Fin d) (hu : 0 ≤ u) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hg : ‖g j‖ ≤ K) (hgt : ‖gt j - g j‖ ≤ u)
    (hq : ∀ i < j, ‖q i‖ = 1) (hp : ∀ i < j, ‖qt i‖ ≤ 2)
    (hqerr : ∀ i < j, ‖qt i - q i‖ ≤ E) :
    ‖qrResidual gt qt j - qrResidual g q j‖ ≤ 5 * (d : ℝ) * (1 + K) * (E + u) := by
  let s := Finset.Iio j
  let t (i : Fin d) := ⟪qt i, gt j⟫ • qt i - ⟪q i, g j⟫ • q i
  have hsum : qrResidual gt qt j - qrResidual g q j = (gt j - g j) - ∑ i ∈ s, t i := by
    dsimp [qrResidual, s, t]
    rw [Finset.sum_sub_distrib]
    abel
  have hi : ∀ i ∈ s, ‖t i‖ ≤ 4 * u + 3 * K * E := by
    intro i hi
    have hij : i < j := Finset.mem_Iio.mp hi
    refine (projectionTerm_error (hq i hij) (hp i hij)).trans ?_
    gcongr
    exact hqerr i hij
  have hn : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.one_le_of_lt j.isLt)
  rw [hsum]
  calc
    _ ≤ ‖gt j - g j‖ + ∑ i ∈ s, ‖t i‖ :=
      (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le s t) ‖gt j - g j‖)
    _ ≤ u + ∑ _i ∈ s, (4 * u + 3 * K * E) := add_le_add hgt (Finset.sum_le_sum hi)
    _ ≤ u + (d : ℝ) * (4 * u + 3 * K * E) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact Finset.card_le_univ s |>.trans_eq (Fintype.card_fin d)
    _ ≤ 5 * (d : ℝ) * (1 + K) * (E + u) := by
      have hdu : u ≤ (d : ℝ) * u := by simpa using mul_le_mul_of_nonneg_right hn hu
      nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) * K by positivity) hu,
        mul_nonneg (show 0 ≤ (d : ℝ) * K by positivity) hE,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hE]

/-- On the good ideal event, all finite input and residual guards pass and each
computed QR column obeys the exponential-in-column-index perturbation bound.
Here `u` bounds both input vector error and one normalization's rounding error. -/
theorem roundedQR_guards_and_bound {d : ℕ} {g gt : GaussianMatrix d}
    (hg : LinearIndependent ℝ g) (round : Space d → Space d)
    {K ζ u : ℝ} (hK : 1 ≤ K) (hζ : 0 < ζ) (hζ₁ : ζ ≤ 1) (hu : 0 ≤ u)
    (hprec : (2 * qrFactor d K ζ) ^ (d + 2) * u ≤ ζ)
    (hinput : ∀ j, ‖g j‖ ≤ K / 2 ∧ ‖gt j - g j‖ ≤ u)
    (hres : ∀ j, 4 * ζ ≤ ‖gramSchmidt ℝ g j‖)
    (hround : ∀ v, ‖round v - v‖ ≤ u) :
    ∀ j, ζ ≤ ‖gt j‖ ∧ ‖gt j‖ ≤ K ∧
      ζ ≤ ‖qrResidual gt (roundedColumns round gt) j‖ ∧
      ‖qrResidual gt (roundedColumns round gt) j‖ ≤ 2 * K ∧
      ‖roundedColumns round gt j - qr g (EuclideanSpace.single j 1)‖ ≤
        (2 * qrFactor d K ζ) ^ (j.val + 1) * u := by
  let F := qrFactor d K ζ
  let q := gramSchmidtNormed ℝ g
  let qt := roundedColumns round gt
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hj := j.isLt
    have hK₀ : 0 ≤ K := by linarith
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.one_le_of_lt j.isLt)
    have hF : 1 ≤ F := by
      dsimp [F, qrFactor]
      apply (le_div_iff₀ hζ).2
      have hk : (1 : ℝ) ≤ (d : ℝ) * (1 + K) := by
        calc
          (1 : ℝ) = 1 * 1 := by norm_num
          _ ≤ _ := by gcongr; linarith
      nlinarith
    have hbase : 1 ≤ 2 * F := by linarith
    let E := (2 * F) ^ j.val * u
    let L := 5 * (d : ℝ) * (1 + K)
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hEu : u ≤ E := by
      exact le_mul_of_one_le_left hu (one_le_pow₀ hbase)
    have hEn : 0 ≤ E := hu.trans hEu
    have hstep : (2 * F) ^ (j.val + 1) * u ≤ ζ := calc
      _ ≤ (2 * F) ^ (d + 2) * u :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase (by omega)) hu
      _ ≤ ζ := hprec
    have hEζ : E ≤ ζ := (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hbase (Nat.le_succ _)) hu).trans hstep
    have hprev (i : Fin d) (hi : i < j) : ‖qt i - q i‖ ≤ E := by
      have h := (ih i hi).2.2.2.2
      rw [qr_column _ hg] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hbase (Nat.succ_le_of_lt (show i.val < j.val from hi))) hu)
    have hq (i : Fin d) : ‖q i‖ = 1 := gramSchmidtNormed_unit_length i hg
    have hp (i : Fin d) (hi : i < j) : ‖qt i‖ ≤ 2 := by
      have hn := norm_sub_norm_le (qt i) (q i)
      rw [hq] at hn
      linarith [hprev i hi]
    let r := gramSchmidt ℝ g j
    let rt := qrResidual gt qt j
    have hr : ‖r‖ ≤ ‖g j‖ := by
      have h := PiLp.norm_apply_le ((qr g).symm (g j)) j
      rw [LinearIsometryEquiv.norm_map, Real.norm_eq_abs, qr_diagonal _ hg,
        abs_of_nonneg (norm_nonneg _)] at h
      exact h
    have herror : ‖rt - r‖ ≤ L * (E + u) := by
      have h := qrResidual_error j hu (by linarith : 0 ≤ K) hEn
        ((hinput j).1.trans (by linarith)) (hinput j).2 (fun i _ ↦ hq i) hp hprev
      rw [qrResidual_ideal g] at h
      exact h
    have hLF : L ≤ F := by
      dsimp [F, L, qrFactor]
      apply (le_div_iff₀ hζ).2
      nlinarith [mul_le_mul_of_nonneg_left hζ₁ hL]
    have hrec : F * (E + u) ≤ (2 * F) ^ (j.val + 1) * u := by
      rw [pow_succ]
      dsimp only [E]
      have h := mul_le_mul_of_nonneg_left hEu (show 0 ≤ F by linarith)
      change F * u ≤ F * ((2 * F) ^ j.val * u) at h
      linarith only [h]
    have hdiff : ‖rt - r‖ ≤ ζ :=
      herror.trans ((mul_le_mul_of_nonneg_right hLF (by positivity)).trans (hrec.trans hstep))
    have hrt := abs_le.mp ((abs_norm_sub_norm_le rt r).trans hdiff)
    have hgt := abs_le.mp ((abs_norm_sub_norm_le (gt j) (g j)).trans (hinput j).2)
    have hrlo : 4 * ζ ≤ ‖r‖ := hres j
    have hghi : ‖g j‖ ≤ K / 2 := (hinput j).1
    have hrt₀ : rt ≠ 0 := by
      apply norm_pos_iff.mp
      linarith [hrt.1]
    have hr₀ : r ≠ 0 := gramSchmidt_ne_zero j hg
    refine ⟨by linarith [hgt.1], by linarith [hgt.2], by linarith [hrt.1],
      by linarith [hrt.2], ?_⟩
    rw [qr_column _ hg]
    change ‖qt j - unitize r‖ ≤ _
    have hyn : qt j = round (unitize rt) := roundedColumns_eq _ _ _
    rw [hyn]
    calc
      _ ≤ ‖round (unitize rt) - unitize rt‖ + ‖unitize rt - unitize r‖ := by
        simpa only [sub_add_sub_cancel] using
          (norm_add_le (round (unitize rt) - unitize rt) (unitize rt - unitize r))
      _ ≤ u + 2 * ‖rt - r‖ / ‖r‖ := add_le_add (hround _) (unitize_sub_le hrt₀ hr₀)
      _ ≤ F * (E + u) := by
        have hstrong : 2 * L / ‖r‖ ≤ F / 2 := by
          calc
            _ ≤ 2 * L / (4 * ζ) := div_le_div_of_nonneg_left (by positivity) (by positivity) hrlo
            _ ≤ F / 2 := by
              have hf : F * ζ = 32 * (d : ℝ) * (1 + K) := by dsimp [F, qrFactor]; field_simp
              apply (div_le_iff₀ (by positivity : 0 < 4 * ζ)).2
              dsimp [L]
              nlinarith [show 0 ≤ (d : ℝ) * (1 + K) by positivity]
        have hu' : u ≤ (F / 2) * (E + u) := by
          calc
            u = (1 / 2 : ℝ) * (u + u) := by ring
            _ ≤ _ := by gcongr
        calc
          _ ≤ u + (2 * L / ‖r‖) * (E + u) := by
            rw [show (2 * L / ‖r‖) * (E + u) = 2 * (L * (E + u)) / ‖r‖ by ring]
            gcongr
          _ ≤ F * (E + u) := by
            have h := mul_le_mul_of_nonneg_right hstrong (by positivity : 0 ≤ E + u)
            linarith
      _ ≤ _ := hrec

end GDD.FiniteCode
