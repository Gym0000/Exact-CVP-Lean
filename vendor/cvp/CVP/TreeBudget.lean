module

public import CVP.OnlinePairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Explicit constants for pages 6–7 of the CVP manuscript

Depth is k+1. Both budgets include the same padding, and reaching the
root limit keeps the prefix that was already emitted. The estimates
before applying the pairing lemma are separated from the probability
of a hit. In particular no success probability is an input.
-/

@[expose] public section
noncomputable section
namespace CVP.TreeBudget
open PairMoments PairStream GroupMoments TreeInduction OnlinePairing
open scoped NNReal ENNReal

def cap (m : ℕ) (_ : ℕ) : ℝ≥0 := 2 / (m : ℝ≥0)

theorem loss_constant (k m : ℕ) :
    loss k (cap m) = ((2:ℝ)^(k+1) - 2) * (2 / (m : ℝ)) := by
  induction k with
  | zero => simp [loss]
  | succ k ih =>
    rw [loss_succ, show shifted (cap m) = cap m from rfl, ih]
    simp only [cap, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_natCast]
    rw [pow_succ (2:ℝ) (k+1)]
    ring

theorem loss_small {k m : ℕ} (hk : 3 ≤ k) (hm : m = 4^(k+1)) :
    loss k (cap m) ≤ 1/8 ∧ (cap m 0 : ℝ) ≤ 1/128 := by
  have value : (cap m 0 : ℝ) = 2/(m:ℝ) := by simp [cap]
  rw [loss_constant, value, hm]
  have hi : (16:ℝ) ≤ 2^(k+1) := by
    exact (show (16:ℝ) = 2^4 by norm_num).trans_le
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have he : (4:ℝ)^(k+1) = (2^(k+1) : ℝ)^2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]
  simp only [Nat.cast_pow, Nat.cast_ofNat, he]
  constructor
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- Only a lower comparison between true and approximate target mass is
needed. No upper multiplicative error on the target appears. -/
theorem hit_factor {a z δ q : ℝ}
    (ha : 0 < a) (hz : 2*a/3 ≤ z) (hd : δ ≤ 1/8) (hq : 0 ≤ q) (hq' : q ≤ 1/128) :
    a / (3+3*a) ≤ (1-δ)^4*z / (1+2*q+z) := by
  have pos : 0 < z := by linarith
  have lower : (7/8:ℝ)^4 ≤ (1-δ)^4 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right lower pos.le) (by positivity))
  nlinarith [mul_le_mul_of_nonneg_left hq' ha.le, mul_pos ha pos]

theorem tail_charge {x : ℝ} {i w : ℕ} (h : x ≤ (2:ℝ)^(i+w)) :
    x / (↑(2^(i+4*w) : ℕ) : ℝ) ≤ 1 / (2:ℝ)^(3*w) := by
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^(3*w))).trans_eq
    (by rw [← pow_add, show i+w+3*w = i+4*w by omega])

variable {α κ : Type*} [DecidableEq κ] (R : Rules α κ)
    {m : ℕ} [NeZero m] (r : ℝ≥0) (p : PMF α) (k : ℕ) (good : α → Prop) [DecidablePred good]

/-- The two exponent inputs j and b may respectively be instantiated
with the raw work exponents m−2d and ⌈u⌉+27d of the paper. -/
theorem padded (hk : 3 ≤ k) (hm : m = 4^(k+1))
    (middle : SupportedCaps R m r p k (cap m))
    (root : partners R (sideMass m r p R k) (tests good) (cap m 0))
    {a : ℝ} (ha : 0 < a) (hz : 2*a/3 ≤ (avg (rootMass R m r p k) (tests good)).toReal)
    {j b w : ℕ} (hlen : (2 * (m:ℝ))^(k+1) * (r:ℝ) ≤ 2^(j+w))
    (hout : (∑' x, rootMass R m r p k x).toReal ≤ 2^(b+w)) :
    a / (3+3*a) - 2 / (2:ℝ)^(3*w) ≤
      ((Poisson.iid (Poisson.routed m p k) (2^(j+4*w))).toOuterMeasure
        {xs | ∃ x ∈ capped R (2^(j+4*w)) (2^(b+4*w)) xs, good x}).toReal := by
  obtain ⟨hd, hq⟩ := loss_small hk hm
  have pos : 0 < avg (rootMass R m r p k) (tests good) :=
    ENNReal.toReal_pos_iff.mp (by linarith : 0 < (avg (rootMass R m r p k)
      (tests good)).toReal) |>.1 |>.bot_lt
  have h := hit_probability R m r p k (cap m) good middle root (by linarith) pos
    (Nat.two_pow_pos (j+4*w)) (Nat.two_pow_pos (b+4*w))
  dsimp only at h
  have f := hit_factor ha hz hd (cap m 0).coe_nonneg hq
  linarith only [h, f, tail_charge hlen, tail_charge hout, show 2/(2:ℝ)^(3*w) =
    1/(2:ℝ)^(3*w) + 1/(2:ℝ)^(3*w) by ring]

/-- A uniform lower bound for both projection and positive-parameter
tasks before the finite-precision leaf error is charged. -/
theorem rare {a : ℝ} {w : ℕ} (hw : 5 ≤ w) (ha : 1/(2:ℝ)^(2*w) ≤ a) :
    1/(12*(2:ℝ)^(2*w)) ≤ a/(3+3*a) - 2/(2:ℝ)^(3*w) := by
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  have h1 : (1:ℝ) ≤ 2^(2*w) := one_le_pow₀ (by norm_num)
  have h2 : (24:ℝ) ≤ 2^w := by
    refine le_trans (by norm_num : (24:ℝ) ≤ 2^5) ?_
    exact pow_le_pow_right₀ (by norm_num) hw
  have low : 1/(6*(2:ℝ)^(2*w)) ≤ a/(3+3*a) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ (by positivity)] at ha
    nlinarith [mul_le_mul_of_nonneg_left h1 hp.le]
  have up : 2/(2:ℝ)^(3*w) ≤ 1/(12*(2:ℝ)^(2*w)) := by
    rw [show 3*w = 2*w + w by omega, pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (2:ℝ)^(2*w))]
  linarith only [low, up, show 1/(6*(2:ℝ)^(2*w)) = 2*(1/(12*(2:ℝ)^(2*w))) by ring]

end CVP.TreeBudget
