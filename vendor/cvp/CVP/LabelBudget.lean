module

public import CVP.SearchBudget
public import CVP.ParityMassPartner
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The direct search or a positive density of usable labels

The proof chooses no branch at runtime. It pays for the two kinds of
discarded labels in the same normalization, at the actual integer b.
-/

@[expose] public section
noncomputable section
namespace CVP.Parameters
open ParityMass ParityMass.Discrete

variable {c : Schedule} {n : ℕ} {s t : ℝ}

/-- Real mass threshold for the two component translates. -/
def threshold (n : ℕ) : ℝ := expTwo (59/100*(n:ℝ))

/-- Bound for the two families of heavy translates, including the
constant needed for a success probability of 2^(-b)/4. -/
theorem Large.heavy (h : Large c n) :
    2 * (3:ℝ)^n / threshold n ≤ (2:ℝ)^(n-labels c n)/4 := by
  have hn := h.hot_le
  have hi := h.trials
  have hb : labels c n ≤ n := by omega
  have ht : 0 < threshold n := expTwo_pos _
  have base : (3:ℝ)^n = expTwo (Real.logb 2 3 * n) := by
    rw [expTwo, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  have goal := expTwo_le h.discarded
  rw [expTwo_add, expTwo_add, expTwo_add, expTwo_nat, expTwo_nat, ← base,
    show expTwo 3 = 8 by rw [expTwo, show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]; norm_num] at goal
  rw [div_le_iff₀ ht]
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < 2^labels c n by positivity)).mp
  calc
    _ = (3:ℝ)^n * 2^labels c n * 8 / 4 := by ring
    _ ≤ 2^n * threshold n / 4 := div_le_div_of_nonneg_right goal (by norm_num)
    _ = _ := by
      rw [show (2:ℝ)^n = 2^(n-labels c n)*2^labels c n by
        rw [← pow_add, Nat.sub_add_cancel hb]]
      ring

theorem Large.tail (h : Large c n) (hs : 0 < s) :
    (2:ℝ)^n * Real.exp (-Real.pi * (2*(labels c n*s^2)) / (2*s^2)) ≤
      (2:ℝ)^(n-labels c n)/2 := by
  have hn := h.hot_le
  have hi := h.trials
  have hb : labels c n ≤ n := by omega
  have conv : Real.exp (-Real.pi * (2*(labels c n*s^2)) / (2*s^2)) =
      expTwo (-(kappa * labels c n)) := by
    unfold expTwo kappa
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    congr 1
    field_simp
  rw [conv, ← expTwo_nat, ← expTwo_add, ← expTwo_sub hb,
    le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  calc
    _ = expTwo ((n:ℝ) + -(kappa * labels c n) + 1) := by
      rw [expTwo_add _ 1, show expTwo 1 = 2 by simp [expTwo]]
    _ ≤ _ := expTwo_le (by linarith only [h.cold_tail])

/-- Both warm calls use the same tolerance as the cold width s. -/
theorem Large.warm (h : Large c n) (hs : 0 < s) (hst : s ≤ t) :
    kappa * (labels c n*s^2) / t^2 ≤ hot c n := by
  have ht := hs.trans_le hst
  rw [div_le_iff₀ (by positivity), ← mul_assoc]
  exact mul_le_mul h.tolerance (pow_le_pow_left₀ hs.le hst _) (sq_nonneg _) (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : AddSubgroup E) [DiscreteTopology K]

/-- The numerator is an actual set of tags from the lattice, and the
denominator is the cardinality of the full uniform label space. -/
theorem dichotomy (h : Large c (rank K)) (hs : 0 < s) (ht : 0 < t) (x : E) (m : K) :
    let n := rank K
    let b := labels c n
    let H := (b:ℝ)*s^2
    ratio K x s ≤ (2:ℝ)^(n-b) ∨
      1/(4*(2:ℝ)^b) ≤ ((light K x m (2*H) t (threshold n)).card:ℝ) /
        Fintype.card (Tag K) := by
  intro n b H
  have hn := h.hot_le
  have hi := h.trials
  have hb : b ≤ n := by unfold b n; omega
  have ass := supply K hs ht (expTwo_pos (59/100*n)) x m (2*H)
  have le : ratio K x s ≤ ((light K x m (2*H) t (threshold n)).card:ℝ) +
      2 * (3:ℝ)^n / threshold n + (2:ℝ)^n *
        Real.exp (-Real.pi * (2*H) / (2*s^2)) := ass
  have heavy : 2 * (3:ℝ)^n / threshold n ≤ (2:ℝ)^(n-b)/4 := h.heavy
  have tail : (2:ℝ)^n * Real.exp (-Real.pi * (2*H)/(2*s^2)) ≤ (2:ℝ)^(n-b)/2 := h.tail hs
  by_cases hd : ratio K x s ≤ (2:ℝ)^(n-b)
  · exact Or.inl hd
  right
  have count : (2:ℝ)^(n-b)/4 ≤ (light K x m (2*H) t (threshold n)).card := by
    linarith only [le,heavy,tail,lt_of_not_ge hd]
  rw [card_tags,Nat.cast_pow,Nat.cast_ofNat, le_div_iff₀ (by positivity)]
  refine le_trans ?_ count
  change 1/(4*(2:ℝ)^b) * 2^n ≤ (2:ℝ)^(n-b)/4
  conv_lhs => rw [← Nat.sub_add_cancel hb, pow_add]
  field_simp
  exact le_rfl

end CVP.Parameters
