module

public import CVP.Parameters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rounding the rank budgets

The divisions used by the program implement exact floors. All large-rank
conditions below hold as soon as the smaller rank reduction is positive.
This is a threshold for the arithmetic inequalities only.
-/

@[expose] public section
namespace CVP.Parameters

def cutoff (c : Schedule) := c.q * 100000 * 100000

variable {c : Schedule} {ρ δ : ℝ} {n : ℕ}

theorem cold_eq (c : Schedule) (n : ℕ) : cold c n = n / cutoff c := by
  rw [cold, labels, hot, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, cutoff, Nat.mul_assoc]

theorem Fits.cutoff_pos (h : Fits c ρ δ) : 0 < cutoff c := by
  have := h.qpos
  unfold cutoff
  positivity

theorem Fits.cold_pos_iff (h : Fits c ρ δ) (n : ℕ) :
    0 < cold c n ↔ cutoff c ≤ n := by
  rw [cold_eq, Nat.pos_iff_ne_zero, Ne, Nat.div_eq_zero_iff, or_iff_right h.cutoff_pos.ne', not_lt]

theorem div_bounds (n d : ℕ) (hd : 0 < d) :
    (↑(n/d) : ℝ) ≤ 1/(d:ℝ) * n ∧ 1/(d:ℝ) * n < ↑(n/d) + 1 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hd', div_lt_iff₀ hd', mul_comm _ (d:ℝ)]
  constructor
  · exact_mod_cast Nat.mul_div_le n d
  · rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ n hd

theorem Fits.floor_hot (h : Fits c ρ δ) (n : ℕ) :
    ↑(hot c n) ≤ gamma c * n ∧ gamma c * n < ↑(hot c n) + 1 :=
  div_bounds n _ h.qpos

theorem Fits.floor_labels (h : Fits c ρ δ) (n : ℕ) :
    ↑(labels c n) ≤ beta c * n ∧ beta c * n < ↑(labels c n) + 1 := by
  rw [labels,hot,Nat.div_div_eq_div_mul,beta,gamma,div_div]
  have e := div_bounds n (c.q*100000) (Nat.mul_pos h.qpos (by decide))
  push_cast at e
  exact e

theorem Fits.floor_cold (h : Fits c ρ δ) (n : ℕ) :
    ↑(cold c n) ≤ alpha c * n ∧ alpha c * n < ↑(cold c n) + 1 := by
  rw [cold_eq]
  have e := div_bounds n (cutoff c) h.cutoff_pos
  rw [cutoff] at e
  push_cast at e
  rw [alpha,beta,gamma,div_div,div_div,cutoff,← mul_assoc (c.q:ℝ)]
  exact e

theorem table_round (n : ℕ) :
    59/100*(n:ℝ) ≤ table n ∧ (table n:ℝ) < 59/100*(n:ℝ)+1 := by
  have a : 59*n ≤ 100*table n := by unfold table; omega
  have b : 100*table n < 59*n+100 := by unfold table; omega
  have a' : 59*(n:ℝ) ≤ 100*table n := by exact_mod_cast a
  have b' : 100*(table n:ℝ) < 59*n+100 := by exact_mod_cast b
  constructor <;> linarith

theorem limit_round (n : ℕ) :
    ↑(limit n) ≤ 3/5*(n:ℝ) ∧ 3/5*(n:ℝ) < ↑(limit n)+1 := by
  have e := div_bounds (3*n) 5 (by decide)
  push_cast at e
  unfold limit
  constructor <;> linarith

theorem block_round (n : ℕ) :
    ↑(block n) ≤ 1/10*(n:ℝ) ∧ 1/10*(n:ℝ) < ↑(block n)+1 := by
  have h := div_bounds n 10 (by decide)
  push_cast at h
  exact h

/-- Integer inequalities used before the large-rank case distinction.
In particular the direct and the two repeated search costs fit even at
ranks for which one or more of the divisions truncate to zero. -/
structure IntegerBounds (c : Schedule) (n : ℕ) : Prop where
  width : 100000 * hot c n ≤ n
  nested : 100000 * labels c n ≤ hot c n ∧ 100000 * cold c n ≤ labels c n
  direct : 156*cold c n ≤ labels c n
  trials : cold c n + labels c n ≤ hot c n
  list : table n + 156*hot c n ≤ n
  padded : limit n + block n + hot c n ≤ n
  triangle : 6*hot c n*c.h ≤ block n

theorem Fits.integer (h : Fits c ρ δ) (n : ℕ) : IntegerBounds c n := by
  have hu : c.q * hot c n ≤ n := Nat.mul_div_le _ _
  have hw := (Nat.mul_le_mul_right (hot c n) h.qmin).trans hu
  have hb : 100000 * labels c n ≤ hot c n := Nat.mul_div_le _ _
  have ha : 100000 * cold c n ≤ labels c n := Nat.mul_div_le _ _
  refine ⟨hw, ⟨hb,ha⟩, by omega, by omega, ?_, ?_, ?_⟩
  · unfold table
    omega
  · unfold limit block
    omega
  · have e := (Nat.mul_le_mul_right (hot c n) h.split.le).trans hu
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr
    exact le_trans (le_of_eq (by ring)) e

/-- A single large-rank record for the label, list, and search arguments. -/
structure Large (c : Schedule) (n : ℕ) : Prop extends IntegerBounds c n where
  cold_pos : 0 < cold c n
  labels_pos : 0 < labels c n
  block_pos : 0 < block n
  grid : 17*cold c n < 16*hot c n ∧ 17*hot c n < n
  length_cap : table n + 18*hot c n ≤ limit n
  tolerance : kappa * labels c n ≤ hot c n
  short : 180*kappa*labels c n + 102*cold c n ≤ hot c n
  cold_tail : (labels c n:ℝ) + 1 ≤ kappa * labels c n
  discarded : Real.logb 2 3 * n + labels c n + 3 ≤ (n:ℝ) + 59/100*n

theorem Fits.large (h : Fits c ρ δ) (hn : cutoff c ≤ n) : Large c n := by
  have hi := h.integer n
  obtain ⟨hb,ha⟩ := hi.nested
  have hc := (h.cold_pos_iff n).mpr hn
  have hw := hi.width
  have bp : 1 ≤ labels c n := by omega
  have bp' : (1:ℝ) ≤ labels c n := by exact_mod_cast bp
  have small : 1000*(labels c n:ℝ)+102*cold c n ≤ hot c n := by
    exact_mod_cast (show 1000*labels c n + 102*cold c n ≤ hot c n by omega)
  have kl := mul_lt_mul_of_pos_right kappa_bounds.1 (zero_lt_one.trans_le bp')
  have ku := mul_lt_mul_of_pos_right kappa_bounds.2 (zero_lt_one.trans_le bp')
  refine ⟨hi,hc,bp,?_,⟨by omega,by omega⟩,?_,?_,?_,?_,?_⟩
  · unfold block; omega
  · unfold table limit; omega
  · linarith [show (0:ℝ) ≤ cold c n from Nat.cast_nonneg _]
  · linarith
  · linarith
  · have slack : 1000*((labels c n:ℝ)+3) ≤ n := by
      exact_mod_cast (show 1000*(labels c n+3) ≤ n by omega)
    linarith only [slack, mul_le_mul_of_nonneg_right log_three.le (Nat.cast_nonneg n),
      (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end CVP.Parameters
