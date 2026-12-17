module

public import CVP.Amplify
import Mathlib.Tactic.NormNum

public section
namespace CVP.Histories

theorem averaging_tree_error
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (n : ℕ) (r : ℕ → ℝ) (hr0 : r 0 = 1)
    (hr : ∀ j < n,
      0 ≤ r j ∧
      (1 - ε) * (r j) ^ 2 ≤ r (j + 1) ∧
      r (j + 1) ≤ (1 + ε) * (r j) ^ 2) :
    ((1 - ε) ^ (2 ^ n - 1 : ℕ) ≤ r n ∧
      r n ≤ (1 + ε) ^ (2 ^ n - 1 : ℕ)) ∧
    (1 - (2 : ℝ) ^ n * ε ≤ r n ∧
      r n ≤ Real.exp ((2 : ℝ) ^ n * ε)) := by
  have hm : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have hp : 0 ≤ 1 + ε := by linarith

  -- The exponent recurrence, with safe natural subtraction.
  have step (a : ℝ) (k : ℕ) :
      a ^ (2 ^ (k + 1) - 1 : ℕ) =
        a * (a ^ (2 ^ k - 1 : ℕ)) ^ 2 := by
    have hpos : 0 < (2 : ℕ) ^ k := by positivity
    have he : (2 : ℕ) ^ (k + 1) - 1 =
        (2 ^ k - 1) * 2 + 1 := by
      rw [pow_succ]
      omega
    rw [he, pow_succ, pow_mul, mul_comm]

  -- Propagate both multiplicative bounds simultaneously.
  have bounds : ∀ k : ℕ, k ≤ n →
      (1 - ε) ^ (2 ^ k - 1 : ℕ) ≤ r k ∧
      r k ≤ (1 + ε) ^ (2 ^ k - 1 : ℕ) := by
    intro k
    induction k with
    | zero => simp [hr0]
    | succ k ih =>
      intro hk
      have hkn : k < n := hk
      obtain ⟨hnn, hlo, hhi⟩ := hr k hkn
      obtain ⟨il, iu⟩ := ih (Nat.le_of_lt hkn)
      rw [step (1 - ε) k, step (1 + ε) k]
      constructor
      · exact (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (pow_nonneg hm _) il 2) hm).trans hlo
      · exact hhi.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hnn iu 2) hp)

  -- Bernoulli's inequality specialized to 1 - ε.
  have bern (k : ℕ) :
      1 - (k : ℝ) * ε ≤ (1 - ε) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      calc
        1 - ((k : ℝ) + 1) * ε
            ≤ (1 - (k : ℝ) * ε) * (1 - ε) := by
              have hsq : 0 ≤ (k : ℝ) * ε ^ 2 := by positivity
              nlinarith
        _ ≤ (1 - ε) ^ k * (1 - ε) :=
          mul_le_mul_of_nonneg_right ih hm

  let d : ℕ := 2 ^ n - 1
  have hd : (d : ℝ) ≤ (2 : ℝ) ^ n := by
    have h : d ≤ (2 : ℕ) ^ n := Nat.sub_le _ _
    exact_mod_cast h
  have hde : (d : ℝ) * ε ≤ (2 : ℝ) ^ n * ε :=
    mul_le_mul_of_nonneg_right hd hε0

  obtain ⟨hl, hu⟩ := bounds n le_rfl
  refine ⟨⟨hl, hu⟩, ?_, ?_⟩
  · calc
      1 - (2 : ℝ) ^ n * ε
          ≤ 1 - (d : ℝ) * ε := sub_le_sub_left hde 1
      _ ≤ (1 - ε) ^ d := bern d
      _ ≤ r n := hl
  · have hexp : 1 + ε ≤ Real.exp ε := by
      linarith [Real.add_one_le_exp ε]
    calc
      r n ≤ (1 + ε) ^ d := hu
      _ ≤ (Real.exp ε) ^ d := pow_le_pow_left₀ hp hexp d
      _ = Real.exp ((d : ℝ) * ε) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp ((2 : ℝ) ^ n * ε) := Real.exp_le_exp.mpr hde
end CVP.Histories
