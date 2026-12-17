module

public import CVP.RankSchedule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Both rectangle terms fit the same integer search budget -/

@[expose] public section
noncomputable section
namespace CVP.Parameters

variable {c : Schedule} {ρ δ : ℝ} {n : ℕ}

/-- Base-two notation for real exponents in the analysis only. -/
def expTwo (x : ℝ) := (2:ℝ)^x

theorem expTwo_pos (x : ℝ) : 0 < expTwo x := by unfold expTwo; positivity

theorem expTwo_le {x y : ℝ} (h : x ≤ y) : expTwo x ≤ expTwo y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem expTwo_add (x y : ℝ) : expTwo (x+y) = expTwo x * expTwo y :=
  Real.rpow_add (by norm_num) x y

theorem expTwo_nat (n : ℕ) : expTwo n = (2:ℝ)^n := Real.rpow_natCast _ _

theorem expTwo_sub {i j : ℕ} (h : j ≤ i) :
    expTwo ((i:ℝ)-j) = (2:ℝ)^(i-j) := by rw [← Nat.cast_sub h, expTwo_nat]

theorem IntegerBounds.hot_le (h : IntegerBounds c n) : hot c n ≤ n := by
  have := h.width
  omega

theorem Fits.preprocessing_le (h : Fits c ρ δ) (n : ℕ) :
    expTwo (ρ*n) * (2:ℝ)^(136*hot c n) ≤ (2:ℝ)^(n-hot c n) := by
  rw [← expTwo_nat, ← expTwo_add, ← expTwo_sub (h.integer n).hot_le]
  apply expTwo_le
  push_cast
  linarith only [(h.floor_hot n).1,
    mul_le_mul_of_nonneg_right h.preprocessing.le (Nat.cast_nonneg n)]

theorem Fits.saved (h : Fits c ρ δ) (n : ℕ) :
    6*(hot c n:ℝ) ≤ theta c * block n := by
  have hh : (0:ℝ) < c.h := by exact_mod_cast (show 0 < c.h from lt_of_lt_of_le (by decide) h.hmin)
  rw [theta,div_mul_eq_mul_div,one_mul,le_div_iff₀ hh]
  exact_mod_cast (h.integer n).triangle

theorem Fits.padding (h : Fits c ρ δ) (n : ℕ) :
    Real.logb 2 3 / 2 * n + 2*(block n:ℝ) + 2*(hot c n:ℝ) ≤ n := by
  linarith only [(block_round n).1, (h.floor_hot n).1,
    mul_le_mul_of_nonneg_right h.margins.rounding.le (Nat.cast_nonneg n)]

/-- F = 2^d and T = 2^k. This is the area contribution with the
actual integer block size. Any stronger saving can use the same bound. -/
theorem Fits.area_term (h : Fits c ρ δ) (n : ℕ) {t : ℝ} (ht : theta c ≤ t) :
    (2:ℝ)^n * ((2:ℝ)^hot c n)^5 * ((2:ℝ)^block n)^(-t) ≤ (2:ℝ)^(n-hot c n) := by
  have saving := (h.saved n).trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
  rw [← pow_mul, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← expTwo_nat, ← expTwo_nat, ← expTwo_sub (h.integer n).hot_le]
  change expTwo _ * expTwo _ * expTwo _ ≤ _
  rw [← expTwo_add, ← expTwo_add]
  apply expTwo_le
  push_cast
  linarith only [saving]

/-- The cost of padding is controlled even if there are many small rectangles. -/
theorem Fits.padding_term (h : Fits c ρ δ) (n : ℕ) :
    (3:ℝ)^((n:ℝ)/2) * (2:ℝ)^hot c n * ((2:ℝ)^block n)^2 ≤ (2:ℝ)^(n-hot c n) := by
  have three : (3:ℝ)^((n:ℝ)/2) = expTwo (Real.logb 2 3 * (n/2:ℝ)) := by
    rw [expTwo, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  rw [three, ← pow_mul, ← expTwo_nat, ← expTwo_nat, ← expTwo_sub (h.integer n).hot_le,
    ← expTwo_add, ← expTwo_add]
  apply expTwo_le
  push_cast
  linarith only [h.padding n]

/-- In the dense case every list has room for a full block, in either orientation. -/
theorem IntegerBounds.block_fits (h : IntegerBounds c n) {u v : ℕ}
    (hu : u ≤ 2^limit n) (dense : 2^n < u*v*2^hot c n) :
    2^block n ≤ v := by
  by_contra! bad
  have hv := Nat.mul_le_mul_right (2^hot c n) (Nat.mul_le_mul hu bad.le)
  rw [← pow_add, ← pow_add] at hv
  exact dense.not_ge (hv.trans (Nat.pow_le_pow_right (by decide) h.padded))

/-- A bound on the expected work before the two separate cutoffs.
All four contributions are charged; the later cap is per orientation. -/
theorem Fits.search_terms (h : Fits c ρ δ) (n : ℕ) {t u v : ℝ} (ht : theta c ≤ t)
    (hu : u ≤ (2:ℝ)^limit n) (hv : v ≤ (2:ℝ)^limit n) :
    u + v + (2:ℝ)^n * ((2:ℝ)^hot c n)^5 * ((2:ℝ)^block n)^(-t) +
      (3:ℝ)^((n:ℝ)/2) * (2:ℝ)^hot c n * ((2:ℝ)^block n)^2 ≤
        4 * (2:ℝ)^(n-hot c n) := by
  have hi := (h.integer n).padded
  have hl : (2:ℝ)^limit n ≤ 2^(n-hot c n) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith only [hu,hv,hl,h.area_term n ht,h.padding_term n]

end CVP.Parameters
