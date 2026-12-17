module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer schedules for the exact CVP algorithm

The fixed natural numbers h and q encode the triangle saving 1/h
and the larger rank reduction 1/q. The external exponents are used
only in proofs. A schedule works for all ranks and input lengths.
-/

@[expose] public section
namespace CVP.Parameters

structure Schedule where
  h : ℕ
  q : ℕ
  deriving Repr, DecidableEq

/-- The same three divisions give the three floors in Section 7. -/
def hot (c : Schedule) (n : ℕ) := n / c.q
def labels (c : Schedule) (n : ℕ) := hot c n / 100000
def cold (c : Schedule) (n : ℕ) := labels c n / 100000
def block (n : ℕ) := n / 10
def table (n : ℕ) := (59*n + 99) / 100
def limit (n : ℕ) := 3*n / 5

/-- Concrete choice for SVP exponent 0.42 and either sufficient triangle saving. -/
def paper : Schedule := ⟨1000, 100000⟩

noncomputable section

def theta (c : Schedule) : ℝ := 1 / c.h
def gamma (c : Schedule) : ℝ := 1 / c.q
def beta (c : Schedule) : ℝ := gamma c / 100000
def alpha (c : Schedule) : ℝ := beta c / 100000
def kappa : ℝ := Real.pi / Real.log 2

/-- The five tests for a fixed schedule. The chosen rank reductions are
independent of the input and of the solver's internal representation. -/
structure Fits (c : Schedule) (ρ δ : ℝ) : Prop where
  hmin : 2 ≤ c.h
  qmin : 100000 ≤ c.q
  split : 60 * c.h < c.q
  triangle : theta c < δ
  preprocessing : ρ + 137 * gamma c < 1

theorem log_three : Real.logb 2 3 < (46:ℝ)/29 := by
  have h : (3:ℝ)^29 < 2^46 := by norm_num
  have e := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) (by positivity) h
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at e
  push_cast at e
  linarith

theorem kappa_bounds : 2 < kappa ∧ kappa < 5 := by
  have h := Real.log_two_gt_d9
  have l : 0 < Real.log 2 := by linarith
  rw [kappa, lt_div_iff₀ l, div_lt_iff₀ l]
  constructor <;> linarith [Real.log_two_lt_d9, Real.pi_gt_three, Real.pi_lt_d2]

/-- No lower bound on the size of either improvement is used. -/
theorem exists_schedule {ρ δ : ℝ} (hρ : ρ < 1) (hδ : 0 < δ) :
    ∃ c, Fits c ρ δ := by
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (lt_min hδ zero_lt_one)
  let h := m+1
  have ht : 1/(h:ℝ) < min δ 1 := by simpa only [h,Nat.cast_add,Nat.cast_one] using hm
  have hpos : (0:ℝ) < h := by unfold h; positivity
  have hlarge : (1:ℝ) < h := by
    have h1 := (lt_min_iff.mp ht).2
    rwa [div_lt_iff₀ hpos, one_mul] at h1
  obtain ⟨k,hk⟩ := exists_nat_gt (137/(1-ρ))
  let q := max k (max 100000 (60*h+1))
  have hq : (137:ℝ)/(1-ρ) < q :=
    hk.trans_le (by exact_mod_cast (le_max_left k (max 100000 (60*h+1))))
  have qmin : 100000 ≤ q := (le_max_left ..).trans (le_max_right ..)
  refine ⟨⟨h,q⟩, ?_, qmin, (show 60*h+1 ≤ q from (le_max_right ..).trans (le_max_right ..)),
    (lt_min_iff.mp ht).1, ?_⟩
  · change 2 ≤ h
    exact_mod_cast hlarge
  · change ρ + 137 * (1/(q:ℝ)) < 1
    have qp : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    rw [div_lt_iff₀ (by linarith : 0 < 1-ρ)] at hq
    rw [← mul_div_assoc, mul_one, ← lt_sub_iff_add_lt', div_lt_iff₀ qp]
    linarith

theorem paper_fits : Fits paper (42/100) (1/648) := by
  constructor <;> norm_num [paper,theta,gamma]

theorem paper_fits_second : Fits paper (42/100) (17/10000) := by
  constructor <;> norm_num [paper,theta,gamma]

theorem paper_alpha : alpha paper = 1/1000000000000000 := by
  norm_num [alpha,beta,gamma,paper]

variable {c : Schedule} {ρ δ : ℝ}

theorem Fits.qpos (h : Fits c ρ δ) : 0 < c.q := lt_of_lt_of_le (by decide) h.qmin

theorem Fits.gamma_bounds (h : Fits c ρ δ) :
    0 < gamma c ∧ gamma c ≤ 1/100000 := by
  have hp : (0:ℝ) < c.q := by exact_mod_cast h.qpos
  exact ⟨div_pos one_pos hp, one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h.qmin)⟩

theorem Fits.theta_bounds (h : Fits c ρ δ) :
    0 < theta c ∧ theta c < min δ 1 ∧ 6*gamma c < theta c * (1/10) := by
  have hp : (1:ℝ) < c.h := by exact_mod_cast (show 1 < c.h from h.hmin)
  have hq : (0:ℝ) < c.q := by exact_mod_cast h.qpos
  have hh : (0:ℝ) < c.h := by linarith
  refine ⟨div_pos one_pos hh, lt_min h.triangle ((div_lt_one hh).mpr hp), ?_⟩
  have step : 60*(c.h:ℝ) < c.q := by exact_mod_cast h.split
  unfold gamma theta
  field_simp
  linarith

/-- All unrounded numerical requirements of Section 7. -/
structure Margins (c : Schedule) (ρ δ : ℝ) : Prop where
  saving : 0 < alpha c
  order : alpha c < beta c ∧ beta c < gamma c
  triangle : 0 < theta c ∧ theta c < min δ 1
  width : 17*gamma c < 1
  preprocess : ρ + 137*gamma c < 1
  direct : 156*alpha c < beta c
  trials : alpha c + beta c < gamma c
  mass : beta c < 59/100 - Real.logb 2 (3/2)
  tolerance : kappa*beta c < gamma c
  size : 59/100 + 18*gamma c < 3/5
  list : 59/100 + 156*gamma c < 1
  short : 180*kappa*beta c + 102*alpha c < gamma c
  blockSize : 3/5 + 1/10 + gamma c < 1
  rounding : Real.logb 2 3 / 2 + 2*(1/10) + 2*gamma c < 1
  subcubic : 6*gamma c < theta c * (1/10)

theorem Fits.margins (h : Fits c ρ δ) : Margins c ρ δ := by
  obtain ⟨hg,hu⟩ := h.gamma_bounds
  obtain ⟨ht,hd,hx⟩ := h.theta_bounds
  have hk := mul_lt_mul_of_pos_right kappa_bounds.2 hg
  have hl := log_three
  have hp : Real.logb 2 (3/2) = Real.logb 2 3 - 1 := by
    rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]
  refine ⟨?_, ⟨?_,?_⟩, ⟨ht,hd⟩, ?_, h.preprocessing, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hx⟩
  all_goals try unfold alpha
  all_goals try unfold beta
  all_goals linarith only [hg, hu, hk, hl, hp]

end
end CVP.Parameters
