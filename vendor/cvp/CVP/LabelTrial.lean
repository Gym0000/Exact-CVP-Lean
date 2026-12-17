module

public import CVP.Amplify
public import CVP.LabelBudget
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace CVP.LabelTrial

open scoped BigOperators

theorem finite_conditional_success
    {Ω L : Type*} [Fintype Ω] [Fintype L] [DecidableEq L]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (active : Ω → Prop) [DecidablePred active]
    (label : Ω → L)
    (hunif : ∀ a : L,
      (Fintype.card L : ℝ) *
        (∑ x, if active x ∧ label x = a then w x else 0) =
      (∑ x, if active x then w x else 0))
    (S : Finset L) (b : ℕ)
    (hsize : Fintype.card L ≤ 4 * 2 ^ b * S.card) :
    (∑ x, if active x then w x else 0) / (4 * 2 ^ b : ℝ) ≤
      ∑ x, if active x ∧ label x ∈ S then w x else 0 := by
  by_cases hc : Fintype.card L = 0
  · let _ : IsEmpty L := Fintype.card_eq_zero_iff.mp hc
    let _ : IsEmpty Ω := ⟨fun x => isEmptyElim (label x)⟩
    simp

  have hn : (0 : ℝ) < Fintype.card L := by
    exact_mod_cast Nat.pos_of_ne_zero hc

  have hd : (0 : ℝ) < 4 * 2 ^ b := by positivity

  have hA : 0 ≤ ∑ x, if active x then w x else 0 := by
    refine Finset.sum_nonneg ?_
    intro x _
    split
    · exact hw x
    · exact le_rfl

  have hpart :
      (∑ a ∈ S, ∑ x, if active x ∧ label x = a then w x else 0) =
      (∑ x, if active x ∧ label x ∈ S then w x else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro x _
    by_cases hx : active x
    · simp [hx, Finset.sum_ite_eq]
    · simp [hx]

  have hmass :
      (Fintype.card L : ℝ) *
        (∑ x, if active x ∧ label x ∈ S then w x else 0) =
      (S.card : ℝ) * (∑ x, if active x then w x else 0) := by
    rw [← hpart, Finset.mul_sum]
    simp_rw [hunif]
    rw [Finset.sum_const, nsmul_eq_mul]

  have hsize' :
      (Fintype.card L : ℝ) ≤ 4 * 2 ^ b * (S.card : ℝ) := by
    exact_mod_cast hsize

  rw [div_le_iff₀ hd]
  apply (mul_le_mul_iff_right₀ hn).mp
  calc
    _ ≤ (4 * 2 ^ b * (S.card : ℝ)) *
        (∑ x, if active x then w x else 0) :=
      mul_le_mul_of_nonneg_right hsize' hA
    _ = _ := by
      rw [← mul_assoc (Fintype.card L : ℝ) _ (4 * 2 ^ b), hmass]
      ring

end CVP.LabelTrial
