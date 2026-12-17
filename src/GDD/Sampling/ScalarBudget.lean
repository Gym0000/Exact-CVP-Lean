module

public import GDD.Sampling.ScalarAttempt
public import GDD.Sampling.ScalarTail
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Explicit scalar rejection budgets and their timeout bound -/

public section

noncomputable section

open scoped Real

namespace GDD.Sampling

/-- Tail parameter for a positive rational TV tolerance. -/
def scalarBudgetT (δ : ℚ) : ℕ := 1 + Nat.clog 2 ⌈4 / δ⌉₊

theorem scalarBudgetT_pos (δ : ℚ) : 0 < scalarBudgetT δ := by
  unfold scalarBudgetT
  omega

/-- The constants in this bound are absolute, independent of width and center. -/
theorem scalarBudgetT_le {δ : ℚ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    (scalarBudgetT δ : ℝ) ≤ 5 + 2 * Real.log (δ : ℝ)⁻¹ := by
  let m : ℕ := ⌈4 / δ⌉₊
  let u : ℝ := (δ : ℝ)⁻¹
  let l := Nat.clog 2 m
  have hδ' : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hu : 1 ≤ u := (one_le_inv₀ hδ').mpr (by exact_mod_cast hδ₁)
  have hm : 1 < m := by
    have h₄ : (4 : ℚ) ≤ 4 / δ := (le_div_iff₀ hδ).mpr (by linarith)
    have hm₄ : 4 ≤ m := by exact_mod_cast h₄.trans (Nat.le_ceil (4 / δ))
    omega
  have hl : 0 < l := Nat.clog_pos (by decide) hm
  have hmb : (m : ℝ) < 8 * u := by
    have ht : (m : ℝ) < (4 : ℝ) / (δ : ℝ) + 1 := by
      exact_mod_cast (Nat.ceil_lt_add_one (show (0 : ℚ) ≤ 4 / δ by positivity))
    rw [div_eq_mul_inv] at ht
    change (m : ℝ) < 4 * u + 1 at ht
    linarith
  have hp : (2 : ℝ) ^ l.pred < m := by exact_mod_cast Nat.pow_pred_clog_lt_self 2 hm
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ l.pred) (hp.trans hmb).le
  rw [Real.log_pow, Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (zero_lt_one.trans_le hu).ne',
    show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow] at hlog
  have hlog₂ : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmul : 3 * Real.log 2 + Real.log u ≤ (3 + 2 * Real.log u) * Real.log 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * Real.log 2 - 1 by linarith [Real.log_two_gt_d9])
      (Real.log_nonneg hu)]
  have hPred : (l.pred : ℝ) ≤ 3 + 2 * Real.log u :=
    (mul_le_mul_iff_of_pos_right hlog₂).mp (hlog.trans hmul)
  have hL : (l : ℝ) = (l.pred : ℝ) + 1 := by
    exact_mod_cast (Nat.succ_pred_eq_of_pos hl).symm
  change ((1 + l : ℕ) : ℝ) ≤ 5 + 2 * Real.log u
  push_cast
  linarith

/-- Maximum number of attempts. The absolute coefficient comes from
`exp(-4π)/18 ≥ 1/(18 * 3^16)` in the acceptance bound. -/
def scalarBudgetJ (T : ℕ) : ℕ := (18 * 3 ^ 16) * T ^ 2

theorem scalarBudgetJ_eq (T : ℕ) : scalarBudgetJ T = (18 * 3 ^ 16) * T ^ 2 := by
  unfold scalarBudgetJ
  rfl

theorem scalarBudgetJ_pos {T : ℕ} (hT : 0 < T) : 0 < scalarBudgetJ T := by
  unfold scalarBudgetJ
  positivity

private theorem half_pow_le_inv_of_clog {x : ℚ} (hx : 0 < x) {l : ℕ}
    (hl : Nat.clog 2 ⌈x⌉₊ ≤ l) : (1 / 2 : ℝ) ^ l ≤ (x : ℝ)⁻¹ := by
  have hceil : (⌈x⌉₊ : ℕ) ≤ 2 ^ l := (Nat.clog_le_iff_le_pow (by decide)).mp hl
  have hle : (x : ℝ) ≤ (2 : ℝ) ^ l := by
    exact_mod_cast (Nat.le_ceil x).trans (by exact_mod_cast hceil : (⌈x⌉₊ : ℚ) ≤ 2 ^ l)
  rw [one_div, inv_pow]
  exact inv_anti₀ (by exact_mod_cast hx) hle

theorem scalarBudgetT_tail {δ : ℚ} (hδ : 0 < δ) :
    (1 / 2 : ℝ) ^ scalarBudgetT δ ≤ (δ : ℝ) / 4 := by
  have h := half_pow_le_inv_of_clog (show 0 < 4 / δ by positivity) (l := scalarBudgetT δ)
    (by unfold scalarBudgetT; omega)
  simpa only [Rat.cast_div, Rat.cast_ofNat, inv_div] using h

theorem exp_neg_nat_le_half_pow (j : ℕ) : Real.exp (-(j : ℝ)) ≤ (1 / 2 : ℝ) ^ j := by
  rw [show -(j : ℝ) = (j : ℝ) * (-1) by ring, Real.exp_nat_mul]
  have hbase : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  exact pow_le_pow_left₀ (Real.exp_pos _).le hbase j

/-- One ideal attempt with the relative Gaussian weights. -/
def idealScalarAttempt (d : ScalarDomain) {q : ℚ} (hq : 0 < q) (b T : ℕ) : PMF (Option ℤ) :=
  scalarAttempt d b T (scalarRelativeWeight d q) (fun k hk ↦
    ⟨(scalarRelativeWeight_pos d q k).le,
      scalarRelativeWeight_le_one d hq ((mem_scalarWindow_iff d b T k).mp hk).1⟩)

theorem idealScalarAttempt_eq (d : ScalarDomain) {q : ℚ} (hq : 0 < q) (b T : ℕ) :
    idealScalarAttempt d hq b T =
      scalarAttempt d b T (scalarRelativeWeight d q) (fun k hk ↦
        ⟨(scalarRelativeWeight_pos d q k).le,
          scalarRelativeWeight_le_one d hq ((mem_scalarWindow_iff d b T k).mp hk).1⟩) := by
  unfold idealScalarAttempt
  rfl

/-- The success probability in one ideal attempt. -/
def scalarAcceptance (d : ScalarDomain) (q : ℚ) (b T : ℕ) : ℝ :=
  scalarRelativeMass d q (scalarWindow d b T) / ((2 ^ scalarIndexBits d b T : ℕ) : ℝ)

theorem idealScalarAttempt_none (d : ScalarDomain) {q : ℚ} (hq : 0 < q) (b T : ℕ) :
    (idealScalarAttempt d hq b T none).toReal = 1 - scalarAcceptance d q b T := by
  rw [none_mass_eq, idealScalarAttempt, scalarAcceptance, scalarRelativeMass_eq]
  simp_rw [scalarAttempt_some, tsum_div_const]

theorem idealScalarAttempt_conditional (d : ScalarDomain) {q : ℚ} (hq : 0 < q) {b T : ℕ}
    (hb : 0 < b) (hT : 0 < T) (k : ℤ) :
    (idealScalarAttempt d hq b T (some k)).toReal =
      (1 - (idealScalarAttempt d hq b T none).toReal) * (scalarTruncated d hq hb hT k).toReal := by
  rw [idealScalarAttempt_none, sub_sub_cancel, scalarTruncated_apply, idealScalarAttempt,
    scalarAttempt_some, scalarAcceptance]
  field_simp [(scalarRelativeMass_pos d hq (scalarWindow_nonempty d hb hT)).ne']

/-- The acceptance rate per attempt is at least `exp(-4π) / (18T)`, uniformly
in the domain, the positive squared width, and the center. -/
theorem scalarAcceptance_lower (d : ScalarDomain) {q : ℚ} (hq : 0 < q) {b T : ℕ}
    (hb : 0 < b) (hT : 0 < T) (hsmall : (b : ℝ) < 2 * max 1 (√(q : ℝ))) :
    Real.exp (-4 * π) / (18 * (T : ℝ)) ≤ scalarAcceptance d q b T := by
  have hcount : 0 < scalarWindowCount d b T :=
    (Nat.zero_le _).trans_lt (scalarWindowIndex_lt (scalarMode_mem_window d hb hT))
  have hn := (pow_indexBits_le_twice_count d b T hcount).trans
    (Nat.mul_le_mul_left 2 (scalarWindowCount_le d b T))
  let m : ℝ := ((2 ^ scalarIndexBits d b T : ℕ) : ℝ)
  have hm : 0 < m := by unfold m; positivity
  have hmle : m ≤ 18 * (b : ℝ) * (T : ℝ) := by
    have ht : m ≤ 2 * (2 * (scalarRadius b T : ℝ) + 1) := by
      dsimp only [m]
      exact_mod_cast hn
    rw [scalarRadius_eq] at ht
    push_cast at ht
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
    nlinarith [mul_le_mul hb' hT' (by norm_num : (0 : ℝ) ≤ 1)
      (Nat.cast_nonneg (α := ℝ) b)]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  unfold scalarAcceptance
  change _ ≤ scalarRelativeMass d q (scalarWindow d b T) / m
  calc
    _ = ((b : ℝ) * Real.exp (-4 * π)) / (18 * (b : ℝ) * T) := by field_simp
    _ ≤ ((b : ℝ) * Real.exp (-4 * π)) / m :=
      div_le_div_of_nonneg_left (by positivity) hm hmle
    _ ≤ _ := div_le_div_of_nonneg_right (scalarWindowMass_lower d hq hb hT hsmall) hm.le

private theorem inv_three_pow_le_exp_neg_four_pi : ((3 : ℝ) ^ 16)⁻¹ ≤ Real.exp (-4 * π) := by
  rw [show -4 * π = -(4 * π) by ring, Real.exp_neg]
  apply inv_anti₀ (Real.exp_pos _)
  calc
    _ ≤ Real.exp (16 : ℝ) := Real.exp_le_exp.mpr (by linarith [Real.pi_lt_four])
    _ = Real.exp 1 ^ 16 := by simpa only [mul_one, Nat.cast_ofNat] using Real.exp_nat_mul 1 16
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _

theorem idealScalarAttempt_timeout_le (d : ScalarDomain) {q : ℚ} (hq : 0 < q) {b T : ℕ}
    (hb : 0 < b) (hT : 0 < T) (hsmall : (b : ℝ) < 2 * max 1 (√(q : ℝ))) :
    (idealScalarAttempt d hq b T none).toReal ^ scalarBudgetJ T ≤ (1 / 2 : ℝ) ^ T := by
  let p := scalarAcceptance d q b T
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hp : 1 / ((18 * 3 ^ 16) * (T : ℝ)) ≤ p := by
    calc
      _ = ((3 : ℝ) ^ 16)⁻¹ / (18 * (T : ℝ)) := by field_simp
      _ ≤ Real.exp (-4 * π) / (18 * (T : ℝ)) :=
        div_le_div_of_nonneg_right inv_three_pow_le_exp_neg_four_pi (by positivity)
      _ ≤ _ := scalarAcceptance_lower d hq hb hT hsmall
  have hJ : (T : ℝ) ≤ (scalarBudgetJ T : ℝ) * p := by
    calc
      _ = (scalarBudgetJ T : ℝ) * (1 / ((18 * 3 ^ 16) * (T : ℝ))) := by
        rw [scalarBudgetJ_eq]
        push_cast
        field_simp
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  have hr : 0 ≤ 1 - p := by
    rw [← idealScalarAttempt_none d hq b T]
    exact ENNReal.toReal_nonneg
  rw [idealScalarAttempt_none]
  change (1 - p) ^ scalarBudgetJ T ≤ _
  calc
    _ ≤ Real.exp (-p) ^ scalarBudgetJ T :=
      pow_le_pow_left₀ hr (Real.one_sub_le_exp_neg p) _
    _ = Real.exp (-((scalarBudgetJ T : ℝ) * p)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(T : ℝ)) := Real.exp_le_exp.mpr (neg_le_neg hJ)
    _ ≤ _ := exp_neg_nat_le_half_pow T

/-- Requested number of dyadic bits for the scalar rejection coin. -/
def scalarBudgetCoinBits (δ : ℚ) : ℕ :=
  3 + Nat.clog 2 ⌈4 * (scalarBudgetJ (scalarBudgetT δ) : ℚ) / δ⌉₊

theorem scalarBudgetCoinBits_error {δ : ℚ} (hδ : 0 < δ) :
    (1 / 2 : ℝ) ^ scalarBudgetCoinBits δ ≤
      (δ : ℝ) / (4 * (scalarBudgetJ (scalarBudgetT δ) : ℝ)) := by
  have hJ := scalarBudgetJ_pos (scalarBudgetT_pos δ)
  have h := half_pow_le_inv_of_clog
    (show 0 < 4 * (scalarBudgetJ (scalarBudgetT δ) : ℚ) / δ by positivity)
    (l := scalarBudgetCoinBits δ) (by unfold scalarBudgetCoinBits; omega)
  simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, inv_div] using h

end GDD.Sampling
