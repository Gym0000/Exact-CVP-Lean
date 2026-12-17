module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

open scoped BigOperators

namespace CVP.BlockSearch

def blocks (a T : ℕ) : ℕ := (a + T - 1) / T

lemma blocks_mul_le (a T : ℕ) :
    blocks a T * T ≤ a + T := by
  unfold blocks
  exact le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)

lemma rounded_pair_le (w z T : ℕ)
    (hw : 0 < w) (hz : 0 < z) (hT : 2 ≤ T) :
    (w + T) * (z + T) ≤ w * z + T ^ 2 * (w + z) := by
  have hs : 2 ≤ w + z := by omega
  have h₁ : 2 * T * (w + z) ≤ T ^ 2 * (w + z) := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right T hT)
  have h₂ : T ^ 2 * 2 ≤ T ^ 2 * (w + z) :=
    Nat.mul_le_mul_left _ hs
  nlinarith only [h₁, h₂]

lemma blocks_pair_le (w z T : ℕ)
    (hw : 0 < w) (hz : 0 < z) (hT : 0 < T) :
    (blocks w T * T) * (blocks z T * T) ≤
      w * z + T ^ 2 * (w + z) := by
  by_cases h : T = 1
  · subst T
    simp [blocks]
  · have hT' : 2 ≤ T := by omega
    exact le_trans
      (Nat.mul_le_mul (blocks_mul_le w T) (blocks_mul_le z T))
      (rounded_pair_le w z T hw hz hT')

lemma blocks_pointwise_le (w z T v : ℕ)
    (hw : 0 < w) (hz : 0 < z)
    (hT : 0 < T) (hTv : T ≤ v) :
    blocks w T * blocks z T * blocks v T * T ^ 3 ≤
      2 * v * (w * z + T ^ 2 * (w + z)) := by
  have hv : blocks v T * T ≤ 2 * v := by
    exact le_trans (blocks_mul_le v T) (by omega)
  calc
    blocks w T * blocks z T * blocks v T * T ^ 3 =
        (blocks v T * T) *
          ((blocks w T * T) * (blocks z T * T)) := by ring
    _ ≤ 2 * v * (w * z + T ^ 2 * (w + z)) :=
      Nat.mul_le_mul hv (blocks_pair_le w z T hw hz hT)

theorem block_search_rounding {ι : Type*}
    (s : Finset ι) (w z : ι → ℕ) (T v : ℕ)
    (hw : ∀ i ∈ s, 0 < w i)
    (hz : ∀ i ∈ s, 0 < z i)
    (hT : 0 < T) (hTv : T ≤ v) :
    (∑ i ∈ s, blocks (w i) T * blocks (z i) T * blocks v T) *
        T ^ 3 ≤
      2 * v * ((∑ i ∈ s, w i * z i) +
        T ^ 2 * (∑ i ∈ s, (w i + z i))) := by
  rw [Finset.sum_mul]
  calc
    (∑ i ∈ s,
        blocks (w i) T * blocks (z i) T * blocks v T * T ^ 3) ≤
        ∑ i ∈ s, 2 * v * (w i * z i + T ^ 2 * (w i + z i)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact blocks_pointwise_le (w i) (z i) T v
        (hw i hi) (hz i hi) hT hTv
    _ = 2 * v * ((∑ i ∈ s, w i * z i) +
          T ^ 2 * (∑ i ∈ s, (w i + z i))) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum]

end CVP.BlockSearch
