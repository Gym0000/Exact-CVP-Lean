import ExactCVP.ReleaseSeries
import Mathlib

/-!
# The unreduced exponential series accumulator

The loop counter is a natural number, while all four registers in the program
are integers. The denominator and power equations describe the exact stored
values, including at iteration zero.
-/

namespace CVPRelease.Expansion

open Series

/-- Specification of the four registers at the head of iteration `k`. -/
structure Invariant (u v : ℤ) (k : ℕ) (a : ExpSum) : Prop where
  index : a.index = (k : ℤ)
  power : a.power = u ^ k
  den : a.den = v ^ k * (k.factorial : ℤ)
  den_pos : 0 < a.den
  den_le_num : a.den ≤ a.num
  value : (a.num : ℝ) / a.den =
    ∑ i ∈ Finset.range (k + 1), ((u : ℝ) / v) ^ i / i.factorial

variable {u v : ℤ} {k : ℕ} {a : ExpSum}

/-- The empty sequence of updates already includes the constant term. -/
theorem invariant_start (u v : ℤ) : Invariant u v 0 ExpSum.start := by
  constructor <;> simp [ExpSum.start]

theorem Invariant.num_pos (s : Invariant u v k a) : 0 < a.num :=
  lt_of_lt_of_le s.den_pos s.den_le_num

/-- The factor used to extend the common denominator is positive. -/
theorem Invariant.factor_pos (s : Invariant u v k a) (hv : 0 < v) :
    0 < v * (a.index + 1) := by
  rw [s.index]
  positivity

/-- Updating the denominator needs only the old denominator and counter. -/
theorem step_den_of_eq (u : ℤ) (hi : a.index = (k : ℤ))
    (hd : a.den = v ^ k * (k.factorial : ℤ)) :
    (a.step u v).den = v ^ (k + 1) * ((k + 1).factorial : ℤ) := by
  simp only [ExpSum.step, hd, hi, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, pow_succ]
  ring

theorem Invariant.step_den (s : Invariant u v k a) :
    (a.step u v).den = v ^ (k + 1) * ((k + 1).factorial : ℤ) :=
  step_den_of_eq u s.index s.den

/-- The old numerator and denominator acquire exactly the same factor. -/
theorem Invariant.step_value (s : Invariant u v k a) (hv : 0 < v) :
    ((a.step u v).num : ℝ) / (a.step u v).den =
      (a.num : ℝ) / a.den + ((u : ℝ) / v) ^ (k + 1) / (k + 1).factorial := by
  have ht : ((v * (a.index + 1) : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast (s.factor_pos hv).ne'
  calc
    _ = (a.num : ℝ) / a.den +
        ((a.power * u : ℤ) : ℝ) / (a.step u v).den := by
      unfold ExpSum.step
      dsimp only
      rw [Int.cast_add, add_div, Int.cast_mul a.num, Int.cast_mul a.den,
        mul_div_mul_right _ _ ht]
    _ = _ := by
      rw [s.step_den, s.power, ← pow_succ, div_pow, div_div]
      push_cast
      rfl

/-- Preservation for one execution of the integer update, from any valid state. -/
theorem Invariant.step (s : Invariant u v k a) (hu : 0 ≤ u) (hv : 0 < v) :
    Invariant u v (k + 1) (a.step u v) := by
  have ht := s.factor_pos hv
  refine ⟨?_, ?_, s.step_den, mul_pos s.den_pos ht, ?_, ?_⟩
  · simp [ExpSum.step, s.index]
  · exact (congrArg (· * u) s.power).trans (pow_succ u k).symm
  · have hf : 0 ≤ a.power * u := by rw [s.power]; positivity
    exact (mul_le_mul_of_nonneg_right s.den_le_num ht.le).trans (le_add_of_nonneg_right hf)
  · rw [Finset.sum_range_succ _ (k + 1), s.step_value hv, s.value]

/-- Direct induction on the program, with no fraction reduction. -/
theorem partialSum_invariant (hu : 0 ≤ u) (hv : 0 < v) (k : ℕ) :
    Invariant u v k (partialSum u v k) := by
  induction k with
  | zero => exact invariant_start u v
  | succ k ih => exact ih.step hu hv

theorem partialSum_den_pos (hu : 0 ≤ u) (hv : 0 < v) (k : ℕ) :
    0 < (partialSum u v k).den :=
  (partialSum_invariant hu hv k).den_pos

theorem partialSum_den_le_num (hu : 0 ≤ u) (hv : 0 < v) (k : ℕ) :
    (partialSum u v k).den ≤ (partialSum u v k).num :=
  (partialSum_invariant hu hv k).den_le_num

theorem partialSum_value (hu : 0 ≤ u) (hv : 0 < v) (k : ℕ) :
    ((partialSum u v k).num : ℝ) / (partialSum u v k).den =
      ∑ i ∈ Finset.range (k + 1), ((u : ℝ) / v) ^ i / i.factorial :=
  (partialSum_invariant hu hv k).value

/-! The register identities themselves do not require sign hypotheses. -/

theorem partialSum_index (u v : ℤ) (k : ℕ) : (partialSum u v k).index = (k : ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [partialSum, ExpSum.step, ih]

theorem partialSum_power (u v : ℤ) (k : ℕ) : (partialSum u v k).power = u ^ k := by
  induction k with
  | zero => exact (pow_zero u).symm
  | succ k ih => exact (congrArg (· * u) ih).trans (pow_succ u k).symm

theorem partialSum_den (u v : ℤ) (k : ℕ) :
    (partialSum u v k).den = v ^ k * (k.factorial : ℤ) := by
  induction k with
  | zero => simp [partialSum, ExpSum.start]
  | succ k ih => exact step_den_of_eq u (partialSum_index u v k) ih

/-- Exact integer numerator. The descending factorial is the product of
the factors from `i+1` through `k`, including the empty product at `i=k`. -/
theorem partialSum_num (u v : ℤ) (k : ℕ) :
    (partialSum u v k).num =
      ∑ i ∈ Finset.range (k + 1), u ^ i * v ^ (k - i) * (k.descFactorial (k - i) : ℤ) := by
  induction k with
  | zero => simp [partialSum, ExpSum.start]
  | succ k ih =>
    rw [Finset.sum_range_succ _ (k + 1)]
    simp only [partialSum, ExpSum.step, partialSum_index, partialSum_power, ih,
      Nat.sub_self, pow_zero, Nat.descFactorial_zero, Nat.cast_one, mul_one]
    rw [Finset.sum_mul, ← pow_succ]
    refine congrArg (· + u ^ (k + 1)) (Finset.sum_congr rfl ?_)
    intro i hi
    have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [show k + 1 - i = k - i + 1 by omega, Nat.succ_descFactorial_succ, pow_succ]
    push_cast
    ring

end CVPRelease.Expansion
