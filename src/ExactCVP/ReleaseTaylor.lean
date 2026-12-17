import ExactCVP.ReleaseSeries
import Mathlib

/-!
# A positive Taylor denominator for the exponential coin

Termwise comparison with the exponential at twice the argument gives
a geometric truncation estimate without factorial estimates or logarithms.
-/
noncomputable section
namespace CVPRelease.Taylor
open CVPRelease.Series

def term (x : ℝ) (i : ℕ) := x^i / (i.factorial:ℝ)
def sum (x : ℝ) (n : ℕ) := ∑ i ∈ Finset.range (n+1), term x i

theorem series (x : ℝ) : HasSum (term x) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem pos {x : ℝ} (hx : 0 ≤ x) (i : ℕ) : 0 ≤ term x i := by
  unfold term
  positivity

theorem interval {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 ≤ sum x n ∧ sum x n ≤ Real.exp x := by
  constructor
  · have h := Finset.single_le_sum (s:=Finset.range (n+1)) (f := term x)
      (fun j _ => pos hx j) (Finset.mem_range.mpr (Nat.succ_pos n))
    simpa only [term, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, sum] using h
  · exact ((series x).summable.sum_le_tsum _ (fun i _ => pos hx i)).trans_eq (series x).tsum_eq

theorem tail {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (2:ℝ)^(n+1) * (Real.exp x - sum x n) ≤ Real.exp (2*x) := by
  have h (x : ℝ) : sum x n + (∑' i, term x (i+(n+1))) = Real.exp x :=
    ((series x).summable.sum_add_tsum_nat_add (n+1)).trans (series x).tsum_eq
  have r (x : ℝ) : Summable (fun i => term x (i+(n+1))) :=
    (summable_nat_add_iff _).mpr (series x).summable
  have le (i : ℕ) : (2:ℝ)^(n+1) * term x (i+(n+1)) ≤ term (2*x) (i+(n+1)) := by
    unfold term
    rw [mul_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  rw [← h x, add_sub_cancel_left, ← tsum_mul_left]
  refine (Summable.tsum_le_tsum le ((r x).mul_left _) (r (2*x))).trans ?_
  exact (le_add_of_nonneg_left (zero_le_one.trans (interval (by positivity : 0 ≤ 2*x) n).1)).trans_eq
    (h (2*x))

theorem reciprocal_error {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    |(sum x n)⁻¹ - Real.exp (-x)| ≤ Real.exp x / 2^(n+1) := by
  obtain ⟨lo, hi⟩ := interval hx n
  have hp : 0 < sum x n := zero_lt_one.trans_le lo
  have ep := Real.exp_pos x
  have h := tail hx n
  rw [two_mul, Real.exp_add] at h
  have ne : (Real.exp x)⁻¹ ≤ (sum x n)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hp hi
  rw [Real.exp_neg, abs_of_nonneg (sub_nonneg.mpr ne), inv_sub_inv hp.ne' ep.ne']
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ ((2:ℝ)^(n+1))]
  exact h.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ep.le lo) ep.le)

theorem exp_le {h : ℕ} {x : ℝ} (hx : x ≤ 4*h) :
    Real.exp x ≤ (2:ℝ)^(8*h) := by
  have he : Real.exp x ≤ Real.exp (((4*h:ℕ):ℝ)*1) := Real.exp_le_exp.mpr (by simpa using hx)
  rw [Real.exp_nat_mul] at he
  rw [show 8*h = 2*(4*h) by omega, pow_mul]
  exact he.trans (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _)

theorem small {h : ℕ} {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 4*h) :
    |(sum x (terms h))⁻¹ - Real.exp (-x)| ≤ (1/2:ℝ)^(h+2) := by
  apply (reciprocal_error hx _).trans
  rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine (mul_le_mul_of_nonneg_right (exp_le hh) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold terms; omega)

end CVPRelease.Taylor
