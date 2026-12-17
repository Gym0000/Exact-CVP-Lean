module

public import CVP.RectangleRate
public import CVP.BucketLookup
public import CVP.BlockIndex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section
noncomputable section
namespace CVP.Recombination


/-
The three contributions are bounded respectively by
  2 * J * C * X,
  2 * J * C * X,
  12 * J * C * X.
Their sum is 16 * J * C * X.
-/

lemma total_fee_bound
    (u v J C X fixed pairFee blockFee total : ℕ)
    (W : ℝ)
    (huJ : u ≤ 2 * J)
    (huX : u ≤ X)
    (hvX : v ≤ X)
    (hfixed : fixed ≤ C * (u + v))
    (hpair : pairFee ≤ C)
    (hfee : (blockFee : ℝ) ≤ (C : ℝ) * W)
    (agg : (total : ℝ) * W ≤ 6 * (u : ℝ) * (X : ℝ)) :
    J * fixed + pairFee * u ^ 2 + blockFee * total ≤
      J * (16 * C * X) := by
  -- Fixed contribution.
  have h₁ : J * fixed ≤ 2 * J * C * X := by
    calc
      J * fixed ≤ J * (C * (u + v)) :=
        Nat.mul_le_mul_left J hfixed
      _ ≤ J * (C * (X + X)) :=
        Nat.mul_le_mul_left J
          (Nat.mul_le_mul_left C (Nat.add_le_add huX hvX))
      _ = 2 * J * C * X := by ring

  -- Pair contribution: use u ≤ 2*J on one factor and u ≤ X on the other.
  have h₂ : pairFee * u ^ 2 ≤ 2 * J * C * X := by
    calc
      pairFee * u ^ 2 = pairFee * (u * u) := by rw [pow_two]
      _ ≤ C * ((2 * J) * X) :=
        Nat.mul_le_mul hpair (Nat.mul_le_mul huJ huX)
      _ = 2 * J * C * X := by ring

  -- Combine the two real-valued inequalities before casting back to ℕ.
  have hblock_real :
      (blockFee : ℝ) * (total : ℝ) ≤
        6 * (C : ℝ) * (u : ℝ) * (X : ℝ) := by
    calc
      (blockFee : ℝ) * (total : ℝ)
          ≤ ((C : ℝ) * W) * (total : ℝ) :=
            mul_le_mul_of_nonneg_right hfee (Nat.cast_nonneg total)
      _ = (C : ℝ) * ((total : ℝ) * W) := by ring
      _ ≤ (C : ℝ) * (6 * (u : ℝ) * (X : ℝ)) :=
            mul_le_mul_of_nonneg_left agg (Nat.cast_nonneg C)
      _ = 6 * (C : ℝ) * (u : ℝ) * (X : ℝ) := by ring

  have hblock_nat : blockFee * total ≤ 6 * C * u * X := by
    exact_mod_cast hblock_real

  have h₃ : blockFee * total ≤ 12 * J * C * X := by
    calc
      blockFee * total ≤ 6 * C * u * X := hblock_nat
      _ ≤ 6 * C * (2 * J) * X :=
        Nat.mul_le_mul_right X (Nat.mul_le_mul_left (6 * C) huJ)
      _ = 12 * J * C * X := by ring

  -- Sum the three bounds: 2 + 2 + 12 = 16.
  calc
    J * fixed + pairFee * u ^ 2 + blockFee * total
        ≤ 2 * J * C * X + 2 * J * C * X + 12 * J * C * X :=
          Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃
    _ = J * (16 * C * X) := by ring


lemma total_fee_bound_log
    (u v C X fixed pairFee blockFee total : ℕ)
    (W : ℝ)
    (hu : 0 < u)
    (huX : u ≤ X)
    (hvX : v ≤ X)
    (hfixed : fixed ≤ C * (u + v))
    (hpair : pairFee ≤ C)
    (hfee : (blockFee : ℝ) ≤ (C : ℝ) * W)
    (agg : (total : ℝ) * W ≤ 6 * (u : ℝ) * (X : ℝ)) :
    let J : ℕ := 2 ^ (Nat.log 2 u)
    J ≤ u ∧
    0 < J ∧
    J * fixed + pairFee * u ^ 2 + blockFee * total ≤
      J * (16 * C * X) := by
  let J : ℕ := 2 ^ (Nat.log 2 u)

  have hJu : J ≤ u := by
    exact Nat.pow_log_le_self 2 (Nat.ne_of_gt hu)

  have hJpos : 0 < J := by
    exact pow_pos (by decide : 0 < (2 : ℕ)) _

  have huJ : u ≤ 2 * J := by
    have hlt : u < 2 ^ (Nat.log 2 u + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) u
    calc
      u ≤ 2 ^ (Nat.log 2 u + 1) := Nat.le_of_lt hlt
      _ = 2 * J := by
        unfold J
        rw [pow_succ, Nat.mul_comm]

  exact ⟨hJu, hJpos,
    total_fee_bound u v J C X fixed pairFee blockFee total W
      huJ huX hvX hfixed hpair hfee agg⟩

end CVP.Recombination
