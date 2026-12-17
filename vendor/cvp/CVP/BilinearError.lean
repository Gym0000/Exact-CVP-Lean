module

public import CVP.LayerLoad
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open scoped BigOperators

namespace CVP.BilinearError

variable {A I : Type*} [Fintype I]

def weightedPairs (F : ℕ → A → I → ℝ)
    (l r : ℕ → A → I → A)
    (k : ℕ) (x : A) (f : A → ℝ) : ℝ :=
  ∑ i, F k x i * f (l k x i) * f (r k x i)

variable (F : ℕ → A → I → ℝ)
variable (l r : ℕ → A → I → A)

-- Monotonicity on nonnegative functions.
lemma conv_mono
    (hF : ∀ k x i, 0 ≤ F k x i)
    (k : ℕ) (x : A) {f g : A → ℝ}
    (hf : ∀ y, 0 ≤ f y)
    (hfg : ∀ y, f y ≤ g y) :
    weightedPairs F l r k x f ≤ weightedPairs F l r k x g := by
  unfold weightedPairs
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (hfg (l k x i)) (hF k x i))
    (hfg (r k x i))
    (hf (r k x i))
    (mul_nonneg (hF k x i)
      ((hf (l k x i)).trans (hfg (l k x i))))

-- Quadratic homogeneity.
lemma conv_scale
    (k : ℕ) (x : A) (c : ℝ) (f : A → ℝ) :
    weightedPairs F l r k x (fun y => c * f y) =
      (c * c) * weightedPairs F l r k x f := by
  unfold weightedPairs
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

-- The exponent satisfies d₀ = 0 and dₖ₊₁ = 2dₖ + 1.
lemma error_pow_succ (a : ℝ) (k : ℕ) :
    a ^ (2 ^ (k + 1) - 1 : ℕ) =
      (a ^ (2 ^ k - 1 : ℕ) * a ^ (2 ^ k - 1 : ℕ)) * a := by
  have hp : 0 < (2 : ℕ) ^ k := by positivity
  have he : (2 ^ (k + 1) - 1 : ℕ) =
      (2 ^ k - 1) + (2 ^ k - 1) + 1 := by
    rw [pow_succ]
    omega
  rw [he, pow_add, pow_one, pow_add]

theorem bilinear_error_propagation
    (μ ν : ℕ → A → ℝ) (z : ℝ) (J : ℕ)
    (hμ : ∀ k x, 0 ≤ μ k x)
    (hν : ∀ k x, 0 ≤ ν k x)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hF : ∀ k x i, 0 ≤ F k x i)
    (hzero : μ 0 = ν 0)
    (hrec : ∀ k, k < J → ∀ x,
      μ (k + 1) x = weightedPairs F l r k x (μ k))
    (herr : ∀ k, k < J → ∀ x,
      (1 - z) * ν (k + 1) x ≤ weightedPairs F l r k x (ν k) ∧
      weightedPairs F l r k x (ν k) ≤ (1 + z) * ν (k + 1) x) :
    ∀ k, k ≤ J → ∀ x,
      (1 - z) ^ (2 ^ k - 1 : ℕ) * ν k x ≤ μ k x ∧
      μ k x ≤ (1 + z) ^ (2 ^ k - 1 : ℕ) * ν k x := by
  have hm : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have hp : 0 ≤ 1 + z := add_nonneg zero_le_one hz0
  intro k
  induction k with
  | zero =>
      intro _ x
      simp [hzero]
  | succ k ih =>
      intro hk x
      have hkJ : k < J := hk
      have ihk := ih (Nat.le_of_lt hkJ)
      let a : ℝ := (1 - z) ^ (2 ^ k - 1 : ℕ)
      let b : ℝ := (1 + z) ^ (2 ^ k - 1 : ℕ)
      have ha : 0 ≤ a := pow_nonneg hm _
      have hb : 0 ≤ b := pow_nonneg hp _
      have hlo : ∀ y, a * ν k y ≤ μ k y :=
        fun y => (ihk y).1
      have hhi : ∀ y, μ k y ≤ b * ν k y :=
        fun y => (ihk y).2
      obtain ⟨hl, hu⟩ := herr k hkJ x
      rw [hrec k hkJ x, error_pow_succ, error_pow_succ]
      constructor
      · calc
          (a * a * (1 - z)) * ν (k + 1) x
              = (a * a) * ((1 - z) * ν (k + 1) x) :=
                mul_assoc _ _ _
          _ ≤ (a * a) * weightedPairs F l r k x (ν k) :=
                mul_le_mul_of_nonneg_left hl (mul_nonneg ha ha)
          _ = weightedPairs F l r k x (fun y => a * ν k y) :=
                (conv_scale F l r k x a (ν k)).symm
          _ ≤ weightedPairs F l r k x (μ k) :=
                conv_mono F l r hF k x
                  (fun y => mul_nonneg ha (hν k y)) hlo
      · calc
          weightedPairs F l r k x (μ k)
              ≤ weightedPairs F l r k x (fun y => b * ν k y) :=
                conv_mono F l r hF k x (hμ k) hhi
          _ = (b * b) * weightedPairs F l r k x (ν k) :=
                conv_scale F l r k x b (ν k)
          _ ≤ (b * b) * ((1 + z) * ν (k + 1) x) :=
                mul_le_mul_of_nonneg_left hu (mul_nonneg hb hb)
          _ = (b * b * (1 + z)) * ν (k + 1) x :=
                (mul_assoc _ _ _).symm

end CVP.BilinearError
