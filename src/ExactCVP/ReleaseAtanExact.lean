import ExactCVP.ReleaseSeries
import GDD.External.Pi.Machin
import Mathlib

/-!
# Exact values of the integer arctangent recurrence

All identities describe the original unreduced states. The counter, power and
sign in state `k` belong to the next term, while the fraction sums the first
`k` terms.
-/

namespace CVPRelease.AtanProof

open Series GDD.External.Pi

/-- Power stored immediately before adding term `k`. -/
theorem atan_power (c : ℤ) (k : ℕ) : (atan c k).power = c ^ (2 * k + 1) := by
  induction k with
  | zero => simp [atan, Atan.start]
  | succ k ih =>
    change (atan c k).power * (c * c) = _
    rw [ih, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
      pow_add c (2 * k + 1) 2, sq]

/-- Odd factor stored immediately before adding term `k`. -/
theorem atan_odd (c : ℤ) (k : ℕ) : (atan c k).odd = ((2 * k + 1 : ℕ) : ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (atan c k).odd + 2 = _
    rw [ih]
    omega

/-- The sign alternates starting at `+1`. -/
theorem atan_sign (c : ℤ) (k : ℕ) : (atan c k).sign = (-1 : ℤ) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change -(atan c k).sign = _
    rw [ih, pow_succ, mul_neg_one]

/-- Exact product accumulated without any fraction reduction. -/
theorem atan_den (c : ℤ) (k : ℕ) :
    (atan c k).den = ∏ i ∈ Finset.range k, ((2 * i + 1 : ℕ) : ℤ) * c ^ (2 * i + 1) := by
  induction k with
  | zero => simp [atan, Atan.start]
  | succ k ih =>
    change (atan c k).den * ((atan c k).odd * (atan c k).power) = _
    rw [Finset.prod_range_succ, ih, atan_odd, atan_power]

theorem atan_den_pos {c : ℤ} (hc : 0 < c) (k : ℕ) : 0 < (atan c k).den := by
  rw [atan_den]
  exact Finset.prod_pos fun _ _ => by positivity

/-- The unreduced cross multiplication implements addition of one fraction. -/
theorem step_value (c : ℤ) (a : Atan) (hd : 0 < a.den) (ht : 0 < a.odd * a.power) :
    ((a.step c).num : ℚ) / (a.step c).den =
      (a.num : ℚ) / a.den + (a.sign : ℚ) / ↑(a.odd * a.power) := by
  have hd' : (a.den : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have ht' : ((a.odd * a.power : ℤ) : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [div_add_div _ _ hd' ht', mul_comm (a.den : ℚ) (a.sign : ℚ)]
  simp only [Atan.step, Int.cast_add, Int.cast_mul]

/-- Rational meaning of the actual numerator and denominator at every iteration. -/
theorem atan_value {c : ℤ} (hc : 0 < c) (k : ℕ) :
    ((atan c k).num : ℚ) / (atan c k).den = arctanPartialSum (1 / (c : ℚ)) k := by
  induction k with
  | zero => simp [atan, Atan.start]
  | succ k ih =>
    have ht : 0 < (atan c k).odd * (atan c k).power := by
      rw [atan_odd, atan_power]
      positivity
    rw [atan, step_value _ _ (atan_den_pos hc k) ht, ih, arctanPartialSum_succ,
      atan_sign, atan_odd, atan_power, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      Int.cast_pow, Int.cast_neg, Int.cast_one, div_mul_eq_div_div_swap, div_pow,
      one_pow, mul_one_div]

end CVPRelease.AtanProof
