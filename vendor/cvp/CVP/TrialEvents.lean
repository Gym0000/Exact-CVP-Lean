module

public import CVP.LabelTrial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open scoped BigOperators

namespace CVP.TrialEvents

variable {Ω : Type*} [Fintype Ω]
variable (w : Ω → ℝ) (E : ℕ → Ω → Prop)
variable [∀ i ω, Decidable (E i ω)]

def Alive (i : ℕ) (ω : Ω) : Prop :=
  ∀ j : Fin i, ¬ E j.val ω

instance (i : ℕ) (ω : Ω) : Decidable (Alive E i ω) := by
  unfold Alive
  infer_instance

def p (i : ℕ) : ℝ :=
  ∑ ω, if Alive E i ω then w ω else 0

omit [Fintype Ω] [∀ i ω, Decidable (E i ω)] in
theorem alive_zero (ω : Ω) : Alive E 0 ω := by
  intro j
  exact Fin.elim0 j

omit [Fintype Ω] [∀ i ω, Decidable (E i ω)] in
theorem alive_succ (i : ℕ) (ω : Ω) :
    Alive E (i + 1) ω ↔ Alive E i ω ∧ ¬ E i ω := by
  constructor
  · intro h
    exact ⟨fun j => h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩,
      h ⟨i, Nat.lt_succ_self i⟩⟩
  · rintro ⟨ha, he⟩ j
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with h | h
    · exact ha ⟨j.val, h⟩
    · rw [h]
      exact he

theorem p_zero : p w E 0 = ∑ ω, w ω := by
  simp [p, alive_zero]

theorem p_succ (i : ℕ) :
    p w E (i + 1) +
      (∑ ω, if Alive E i ω ∧ E i ω then w ω else 0) =
    p w E i := by
  unfold p
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases ha : Alive E i ω <;>
    by_cases he : E i ω <;>
    simp [alive_succ, ha, he]

theorem failure_bound (hw : ∀ ω, 0 ≤ w ω)
    (n : ℕ) (R : Ω → Prop) [DecidablePred R]
    (guarantee : ∀ ω, (∃ i : Fin n, E i.val ω) → R ω) :
    (∑ ω, if ¬ R ω then w ω else 0) ≤ p w E n := by
  unfold p
  apply Finset.sum_le_sum
  intro ω _
  by_cases hr : R ω
  · rw [ite_eq_right (not_not.mpr hr)]
    split
    · exact hw ω
    · exact le_rfl
  · have ha : Alive E n ω := by
      intro j hj
      exact hr (guarantee ω ⟨j, hj⟩)
    rw [ite_eq_left hr, ite_eq_left ha]

-- Both trials inspect the same fair bit.
def fair (_b : Bool) : ℝ := 1 / 2

def bitEvent (_ : ℕ) (b : Bool) : Prop := b = true

instance (i : ℕ) (b : Bool) : Decidable (bitEvent i b) := by
  unfold bitEvent
  infer_instance

def marginal (i : ℕ) : ℝ :=
  ∑ b : Bool, if ¬ bitEvent i b then fair b else 0

theorem same_bit_counterexample :
    (∑ b : Bool, fair b) = 1 ∧
    marginal 0 = 1 / 2 ∧
    marginal 1 = 1 / 2 ∧
    p fair bitEvent 2 = 1 / 2 ∧
    marginal 0 * marginal 1 = 1 / 4 ∧
    p fair bitEvent 2 ≠ marginal 0 * marginal 1 := by
  norm_num [p, marginal, Fintype.sum_bool, alive_succ,
    alive_zero, bitEvent, fair]

end CVP.TrialEvents
