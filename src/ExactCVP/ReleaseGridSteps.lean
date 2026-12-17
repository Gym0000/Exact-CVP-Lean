import CVP.GaussianGrowth
import CVP.ParityMassDiscrete
import CVP.GaussianRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite geometric grid for the Gaussian doubling ratio

Only the grid is computed. The choice of useful positions on it is existential.
The index bound counts transitions, so the grid also includes position zero.
-/

namespace CVPRelease.Grid

open CVP.GaussianMass CVP.ParityMass.Discrete

/-- The number of transitions used to cover a dyadic range of height H. -/
def steps (n H : ℕ) : ℕ := 2 * n * H

/-- Unreduced nonnegative rational data, in numerator-denominator order.
The validity proofs below establish positive denominators on the grid. -/
abbrev Width := ℕ × ℕ

/-- Rational multiplier, with the harmless value one at rank zero. -/
def factor (n : ℕ) : Width := if n = 0 then (1, 1) else (2*n+1, 2*n)

/-- The exact width at a given position. Keeping natural powers explicit
makes these programs independent of theorems about rational normalization. -/
def width (s₀ : Width) (n i : ℕ) : Width :=
  (s₀.1 * Nat.pow (factor n).1 i, s₀.2 * Nat.pow (factor n).2 i)

/-- A closed grid in increasing index order. -/
def grid (s₀ : Width) (n H : ℕ) : List Width :=
  (List.range (steps n H + 1)).map (width s₀ n)

/-- Squared rational data for algorithms parameterized by the variance. -/
def square (q : Width) : Width := (q.1 * q.1, q.2 * q.2)

theorem grid_length (s₀ : Width) (n H : ℕ) :
    (grid s₀ n H).length = 2 * n * H + 1 := by
  simp [grid, steps]

theorem grid_get (s₀ : Width) {n H i : ℕ} (hi : i ≤ steps n H) :
    (grid s₀ n H)[i]'(by rw [grid_length]; exact Nat.lt_succ_of_le hi) = width s₀ n i := by
  simp [grid]

theorem mem_grid {s₀ q : Width} {n H : ℕ} :
    q ∈ grid s₀ n H ↔ ∃ i ≤ steps n H, width s₀ n i = q := by
  simp [grid]

theorem width_den_pos {q : Width} (hq : 0 < q.2) (n i : ℕ) :
    0 < (width q n i).2 := by
  have h : 0 < (factor n).2 := by
    unfold factor
    split
    · exact Nat.one_pos
    · simp only
      omega
  exact Nat.mul_pos hq (pow_pos h i)

noncomputable section

variable {n i j N H a b : ℕ} {s₀ : ℝ}

/-- Real interpretation of rational width data. -/
def value (q : Width) : ℝ := (q.1 : ℝ) / q.2

/-- Analytic extension to arbitrary positive real starting widths. -/
def scale (s₀ : ℝ) (n i : ℕ) : ℝ := s₀ * value (factor n) ^ i

theorem factor_value (n : ℕ) : value (factor n) = 1 + 1 / (2 * (n : ℝ)) := by
  by_cases hn : n = 0
  · simp [hn, value, factor]
  simp only [value, factor, ite_eq_right hn]
  push_cast
  have pn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  field_simp

theorem width_value (q : Width) (n i : ℕ) :
    value (width q n i) = scale (value q) n i := by
  change ((q.1 * (factor n).1 ^ i : ℕ) : ℝ) / ((q.2 * (factor n).2 ^ i : ℕ) : ℝ) = _
  rw [scale, value, value, div_pow, div_mul_div_comm]
  push_cast
  rfl

theorem value_square (q : Width) : value (square q) = (value q)^2 := by
  simp [square, value, sq, div_mul_div_comm]

theorem sqrt_square (q : Width) :
    Real.sqrt (((square q).1 : ℚ) / (square q).2 : ℚ) = value q := by
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  change Real.sqrt (value (square q)) = value q
  rw [value_square, Real.sqrt_sq (by unfold value; positivity)]

theorem factor_gt_one (hn : 0 < n) : 1 < value (factor n) := by
  rw [factor_value]
  exact lt_add_of_pos_right _ (by positivity)

theorem scale_zero (s₀ : ℝ) (n : ℕ) : scale s₀ n 0 = s₀ := by simp [scale]

theorem scale_succ (s₀ : ℝ) (n i : ℕ) :
    scale s₀ n (i+1) = scale s₀ n i * value (factor n) := by
  rw [scale, scale, pow_succ, mul_assoc]

theorem scale_pos (hs : 0 < s₀) (n i : ℕ) : 0 < scale s₀ n i := by
  rw [scale, factor_value]
  positivity

theorem scale_strictMono (hn : 0 < n) (hs : 0 < s₀) : StrictMono (scale s₀ n) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [scale_succ]
  exact lt_mul_of_one_lt_right (scale_pos hs _ _) (factor_gt_one hn)

/-- Bernoulli's inequality supplies a full doubling in each block of 2n transitions. -/
theorem factor_block (hn : 0 < n) : 2 ≤ value (factor n) ^ (2*n) := by
  rw [factor_value]
  have h : (0:ℝ) < 2 * n := by positivity
  refine le_trans ?_ (one_add_mul_le_pow (a := 1 / (2 * (n:ℝ))) (by
    exact le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)) (2*n))
  push_cast
  rw [mul_one_div, div_self h.ne']
  norm_num

theorem dyadic_coverage (hn : 0 < n) (hs : 0 < s₀) (H : ℕ) :
    s₀ * 2 ^ H ≤ scale s₀ n (steps n H) := by
  rw [scale, steps, pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (factor_block hn) _) hs.le

/-- In base two, the log increment times the intrinsic rank is strictly below one. -/
theorem factor_log_lt_one (hn : 0 < n) : (n:ℝ) * Real.logb 2 (value (factor n)) < 1 := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have hf := factor_gt_one hn
  have h := Real.log_lt_sub_one_of_pos (zero_lt_one.trans hf) hf.ne'
  rw [factor_value, add_sub_cancel_left] at h
  rw [Real.logb, factor_value, ← mul_div_assoc, div_lt_iff₀ (Real.log_pos (by norm_num))]
  calc
    _ < (n:ℝ) * (1 / (2 * n)) := mul_lt_mul_of_pos_left h pn
    _ = 1 / 2 := by field_simp
    _ < _ := by linarith only [Real.log_two_gt_d9]


/-- The first position reaching a threshold overshoots it by less than one.
Only transitions strictly before the last index are used. -/
theorem first_crossing {f : ℕ → ℝ} {t : ℝ} (h₀ : f 0 < t) (hN : t ≤ f N)
    (jump : ∀ k < N, f (k+1) - f k < 1) :
    ∃ k ≤ N, t ≤ f k ∧ f k < t + 1 ∧ ∀ l, t ≤ f l → k ≤ l := by
  classical
  have reach : ∃ k, t ≤ f k := ⟨N, hN⟩
  let k := Nat.find reach
  have hk : t ≤ f k := Nat.find_spec reach
  have last : k ≤ N := Nat.find_min' reach hN
  refine ⟨k, last, hk, ?_, fun _ hl => Nat.find_min' reach hl⟩
  have pos : k ≠ 0 := fun e => h₀.not_ge (e ▸ hk)
  have prev : f (k-1) < t := lt_of_not_ge (Nat.find_min reach (show k-1 < k by omega))
  have h := jump (k-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
  linarith only [prev, h]

variable {E : Type*} [NormedAddCommGroup E] (L : AddSubgroup E)

/-- The width and the inclusive Gaussian constraints required by a rank budget. -/
def Admissible (d : ℕ) (s : ℝ) : Prop :=
  0 < s ∧ 16 * (d:ℝ) ≤ logRatio L s ∧ logRatio L s ≤ 17 * (d:ℝ)

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem grid_logRatio_mono (hn : 0 < n) (hs : 0 < s₀) :
    Monotone (fun k => logRatio L (scale s₀ n k)) :=
  fun _ _ hij => logRatio_mono L (scale_pos hs _ _) ((scale_strictMono hn hs).monotone hij)

/-- The variation bound is applied to the actual consecutive widths.
A rank upper bound suffices for this local estimate. -/
theorem grid_jump (hn : 0 < n) (hr : rank L ≤ n) (hs : 0 < s₀) (k : ℕ) :
    0 ≤ logRatio L (scale s₀ n (k+1)) - logRatio L (scale s₀ n k) ∧
    logRatio L (scale s₀ n (k+1)) - logRatio L (scale s₀ n k) < 1 := by
  have hk := scale_pos hs n k
  have h := logRatio_variation L hk ((scale_strictMono hn hs).monotone (Nat.le_succ k))
  have diff := sub_nonneg.mpr (grid_logRatio_mono L hn hs (Nat.le_succ k))
  rw [abs_of_nonneg diff, scale_succ, mul_div_cancel_left₀ _ hk.ne'] at h
  refine ⟨diff, h.trans_lt (lt_of_le_of_lt ?_ (factor_log_lt_one hn))⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr)
    (Real.logb_nonneg (by norm_num) (factor_gt_one hn).le)

/-- The ordered pair of positions is obtained without testing Gaussian masses.
Equal budgets may use the same position. The upper bounds include equality. -/
theorem ordered_of_endpoints (hr : rank L ≤ n) (hs : 0 < s₀)
    (start : logRatio L s₀ < 1) (finish : (n:ℝ) - 1 ≤ logRatio L (scale s₀ n N))
    (ha : 0 < a) (hab : a ≤ b) (fit : 17*b < n) :
    ∃ i j, i ≤ j ∧ j ≤ N ∧ scale s₀ n i ≤ scale s₀ n j ∧
      Admissible L a (scale s₀ n i) ∧ Admissible L b (scale s₀ n j) := by
  have hn : 0 < n := by omega
  let f := fun k => logRatio L (scale s₀ n k)
  have jump (k : ℕ) (_ : k < N) : f (k+1) - f k < 1 := (grid_jump L hn hr hs k).2
  have cross (d : ℕ) (hd : 0 < d) (hdb : d ≤ b) :
      ∃ i ≤ N, Admissible L d (scale s₀ n i) ∧ ∀ l, 16 * (d:ℝ) ≤ f l → i ≤ l := by
    have dp : (1:ℝ) ≤ d := by exact_mod_cast hd
    have lo : f 0 < 16 * (d:ℝ) := by
      dsimp only [f]
      rw [scale_zero]
      linarith only [dp, start]
    have hi : 16 * (d:ℝ) ≤ f N := by
      have bound : 16 * (d:ℝ) + 1 ≤ n := by
        exact_mod_cast (show 16*d+1 ≤ n by omega)
      exact le_trans (by linarith only [bound] : 16 * (d:ℝ) ≤ (n:ℝ)-1) finish
    obtain ⟨i, hiN, low, high, first⟩ := first_crossing lo hi jump
    exact ⟨i, hiN, ⟨scale_pos hs _ _, low, high.le.trans (by linarith only [dp])⟩, first⟩
  obtain ⟨i, _, ci, first⟩ := cross a ha hab
  obtain ⟨j, hj, cj, _⟩ := cross b (ha.trans_le hab) le_rfl
  have ij := first j (le_trans (by exact_mod_cast Nat.mul_le_mul_left 16 hab) cj.2.1)
  exact ⟨i, j, ij, hj, (scale_strictMono hn hs).monotone ij, ci, cj⟩

end
end CVPRelease.Grid
