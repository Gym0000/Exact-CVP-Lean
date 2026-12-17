module

public import LinftySVP.Algorithm.Schedule
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section


/-!
# Finite parameter computations

The computations below use natural numbers and rational comparisons only.
Their mathematical specifications are related to the unique schedule from
`Schedule`.  These are executable Lean computations, not RAM certificates;
the instruction and representation refinement belongs to T23/T24.
-/

namespace LinftySVP.Algorithm

set_option maxHeartbeats 1000000

/-- Rational comparison used by the finite search for the public depth. -/
def depthTest (n j : ℕ) : Prop :=
  16 * (n : ℚ) ^ 5 * ((n : ℚ) + 1) ≤
    (1 + 1 / (n : ℚ) ^ 3) * (20 / 19 : ℚ) ^ j

instance (n j : ℕ) : Decidable (depthTest n j) := inferInstanceAs (Decidable (_ ≤ _))

theorem depthTest_iff (n j : ℕ) :
    depthTest n j ↔ targetRatio n ≤ widthRatio n j := by
  unfold depthTest
  rw [targetRatio_eq]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  norm_num [widthRatio, eta, gamma]

/-- A simple, effective termination bound, independent of real logarithms. -/
def depthSearchBound (n : ℕ) : ℕ := 304 * (n + 1) ^ 6

theorem depthTest_searchBound (n : ℕ) : depthTest n (depthSearchBound n) := by
  rw [depthTest_iff]
  have hb := one_add_mul_le_pow (a := (1 / 19 : ℝ)) (by norm_num)
    (depthSearchBound n)
  have hb' : 16 * ((n : ℝ) + 1) ^ 6 ≤ gamma⁻¹ ^ depthSearchBound n := by
    norm_num [depthSearchBound, gamma] at hb ⊢
    nlinarith
  exact (targetRatio_le n).trans (hb'.trans (by
    unfold widthRatio
    exact le_mul_of_one_le_left (pow_nonneg gamma_inv_pos.le _)
      (by linarith [eta_nonneg n])))

/-- Least rationally checked reaching level; the existence proof supplies a
finite bound, while the comparison and search are executable. -/
def computedDepth (n : ℕ) : ℕ := Nat.find ⟨depthSearchBound n, depthTest_searchBound n⟩

/-- Polynomial node-count allowance of equation (polynomial-parameters). -/
def Q (n : ℕ) : ℕ := 2 ^ (computedDepth n + 2)

/-- The upper binary logarithm is computed by integer division. -/
def h (n : ℕ) : ℕ := Nat.clog 2 (Q n * (n + 2) ^ 10)

/-- Integer comparison for the ceiling of the exponential square root. -/
def rootTest (n k : ℕ) : Prop := 9 ^ n ≤ 2 ^ n * k ^ 2

instance (n k : ℕ) : Decidable (rootTest n k) := inferInstanceAs (Decidable (_ ≤ _))

theorem rootTest_three_pow (n : ℕ) : rootTest n (3 ^ n) := by
  unfold rootTest
  have heq : (3 ^ n) ^ 2 = 9 ^ n := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [heq]
  exact Nat.le_mul_of_pos_left _ (by positivity)

/-- The least integer specified in the paper, found using integer comparisons. -/
def k (n : ℕ) : ℕ := Nat.find ⟨3 ^ n, rootTest_three_pow n⟩

/-- The list intensity parameter, entirely computed in the integers. -/
def N (n : ℕ) : ℕ := 2 ^ (3 * h n) * k n

/-- The rational retention probability, with an explicitly nonzero denominator. -/
def q (n : ℕ) : ℚ := (40 / 19 : ℚ) ^ n / (N n : ℚ)

end LinftySVP.Algorithm
