module

public import CVP.SearchBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Aggregating the integer budgets for the two searches

The factors in this file count the exponential parts only. The number
of grid pairs, amplification factor, and per-call overhead are accounted
for separately. Nothing depends on a pair being admissible.
-/

@[expose] public section
namespace CVP.Parameters

def listWork (n d a : ℕ) := 2^(n-d) + 2^(a+155*d)
def directWork (c : Schedule) (n : ℕ) := listWork n (cold c n) (n-labels c n)
def componentWork (c : Schedule) (n : ℕ) := listWork n (hot c n) (table n)
def searchWork (c : Schedule) (n : ℕ) := 2^(n-hot c n)

/-- Two lists and two separately capped orientations in a repeated trial. -/
def trialWork (c : Schedule) (n : ℕ) := 2*componentWork c n + 2*searchWork c n

/-- A preprocessing allowance, one cold call, and all repeated trials. -/
def work (c : Schedule) (n : ℕ) :=
  searchWork c n + directWork c n + 2^labels c n * trialWork c n

/-- Budget before aggregating the polynomial and subexponential multipliers.
The argument u is an upper bound on the complete multiplier per call,
including verification, timeouts and failed branches. -/
def budget (c : Schedule) (n grids reps u : ℕ) :=
  searchWork c n*u + grids*(directWork c n*u + (2^labels c n * reps)*(trialWork c n*u))

variable {c : Schedule} {n : ℕ} {ρ δ : ℝ}

theorem IntegerBounds.cold_le (h : IntegerBounds c n) : cold c n ≤ n := by
  have := h.hot_le
  have := h.trials
  omega

theorem IntegerBounds.direct_work (h : IntegerBounds c n) :
    directWork c n ≤ 2*2^(n-cold c n) := by
  have := h.hot_le
  have := h.trials
  have := h.direct
  unfold directWork listWork
  rw [two_mul]
  exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) _

theorem IntegerBounds.component_work (h : IntegerBounds c n) :
    componentWork c n ≤ 2 * searchWork c n := by
  have := h.list
  unfold componentWork listWork searchWork
  rw [two_mul]
  exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) _

theorem IntegerBounds.amplified_search (h : IntegerBounds c n) :
    2^labels c n * searchWork c n ≤ 2^(n-cold c n) := by
  have := h.trials
  have := h.hot_le
  rw [searchWork, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem IntegerBounds.total (h : IntegerBounds c n) :
    work c n ≤ 9*2^(n-cold c n) := by
  have base : searchWork c n ≤ 2^(n-cold c n) := by
    have := h.trials
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have repeated : 2^labels c n * trialWork c n ≤ 6*2^(n-cold c n) := by
    calc
      _ ≤ 2^labels c n * (6*searchWork c n) :=
        Nat.mul_le_mul_left _ (by unfold trialWork; have := h.component_work; omega)
      _ = 6*(2^labels c n * searchWork c n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h.amplified_search
  unfold work
  have := h.direct_work
  omega

theorem budget_le (c : Schedule) (n grids reps u : ℕ) :
    budget c n grids reps u ≤ (grids+1)*(reps+1)*u * work c n := by
  unfold budget work
  have a : searchWork c n*u ≤ (grids+1)*(reps+1)*u*searchWork c n := by
    rw [mul_assoc _ u, mul_comm (searchWork c n)]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have b : grids * (directWork c n*u) ≤ (grids+1)*(reps+1)*u*directWork c n := by
    rw [mul_assoc _ u, mul_comm (directWork c n)]
    exact Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega)))
  have d : grids * (2^labels c n * reps * (trialWork c n * u)) ≤
      (grids+1)*(reps+1)*u*(2^labels c n * trialWork c n) := by
    calc
      _ = grids*reps * (u * (2^labels c n * trialWork c n)) := by ring
      _ ≤ (grids+1)*(reps+1) * (u * (2^labels c n * trialWork c n)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
      _ = _ := by ring
  rw [mul_add grids, mul_add ((grids+1)*(reps+1)*u), mul_add ((grids+1)*(reps+1)*u)]
  omega

theorem Fits.total (h : Fits c ρ δ) (n : ℕ) :
    (work c n : ℝ) ≤ 18 * expTwo ((1-alpha c)*n) := by
  have hi := h.integer n
  have s : (work c n : ℝ) ≤ 9 * (2:ℝ)^(n-cold c n) := by exact_mod_cast hi.total
  rw [← expTwo_sub hi.cold_le] at s
  have e := expTwo_le (show (n:ℝ)-cold c n ≤ (1-alpha c)*n + 1 by
    linarith only [(h.floor_cold n).2])
  rw [expTwo_add, show expTwo 1 = 2 by simp [expTwo]] at e
  linarith only [s,e]

/-- Every rank, including those below the first nonzero rank saving. -/
theorem Fits.budget (h : Fits c ρ δ) (n grids reps u : ℕ) :
    (Parameters.budget c n grids reps u : ℝ) ≤
      18 * expTwo ((1-alpha c)*n) * (((grids+1)*(reps+1)*u : ℕ):ℝ) := by
  have b := Nat.cast_le (α := ℝ) |>.mpr (budget_le c n grids reps u)
  rw [Nat.cast_mul, mul_comm] at b
  exact b.trans (mul_le_mul_of_nonneg_right (h.total n) (by positivity))

end CVP.Parameters
