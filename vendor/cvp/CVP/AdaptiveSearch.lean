module

public import CVP.TrialFiber
public import CVP.ListFailure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Amplification on the live histories of one finite experiment

Condition the label draw and both subsequent estimates on the same open
trials. This permits early stopping and dependence between previous trials.
No multiplication of marginal failure probabilities is used.
-/

public section
namespace CVP.TrialEvents
open Finset

variable {Ω L : Type*} [Fintype Ω] [Fintype L] [DecidableEq L]

theorem amplify_live
    (b t n : ℕ) (budget : 32 * 2 ^ b * t ≤ n)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (norm : ∑ ω, w ω ≤ 1)
    (E : ℕ → Ω → Prop) [∀ i ω, Decidable (E i ω)]
    (draw : ℕ → Ω → L) (S : Finset L) (size : Fintype.card L ≤ 4 * 2 ^ b * #S)
    (ready : ℕ → Ω → Prop) [∀ i ω, Decidable (ready i ω)]
    (uniform : ∀ i < n, ∀ a : L, (Fintype.card L : ℝ) *
      (∑ ω, if Alive E i ω ∧ draw i ω = a then w ω else 0) = p w E i)
    (lists : ∀ i < n, (∑ ω, if Alive E i ω ∧ draw i ω ∈ S then w ω else 0) / 2 ≤
      ∑ ω, if Alive E i ω ∧ draw i ω ∈ S ∧ ready i ω then w ω else 0)
    (search : ∀ i < n, (∑ ω, if Alive E i ω ∧ draw i ω ∈ S ∧ ready i ω then w ω else 0) / 4 ≤
      ∑ ω, if Alive E i ω ∧ E i ω then w ω else 0)
    (R : Ω → Prop) [DecidablePred R] (guarantee : ∀ ω, (∃ i : Fin n, E i.val ω) → R ω) :
    (∑ ω, if ¬ R ω then w ω else 0) ≤ Real.exp (-(t:ℝ)) := by
  apply (failure_bound w E hw n R guarantee).trans
  refine Amplify.repeated_trials b t n (p w E) (by rwa [p_zero]) ?_ budget
  intro i hi
  have hsel := LabelTrial.finite_conditional_success w hw (Alive E i)
    (draw i) (uniform i hi) S b size
  exact Amplify.one_trial_step b _ _ _ _ _ hsel (lists i hi) (search i hi)
    (le_sub_iff_add_le.mpr (p_succ w E i).le)

omit [DecidableEq L] in
theorem tag_count (S : Finset L) (b : ℕ) (h : 1/(4*(2:ℝ)^b) ≤
    (S.card:ℝ) / Fintype.card L) : Fintype.card L ≤ 4 * 2 ^ b * S.card := by
  by_cases hz : Fintype.card L = 0
  · rw [hz]; exact Nat.zero_le _
  have hp : (0:ℝ) < Fintype.card L := by exact_mod_cast Nat.pos_of_ne_zero hz
  rw [div_le_div_iff₀ (by positivity) hp,one_mul,mul_comm] at h
  exact_mod_cast h

end CVP.TrialEvents

namespace CVP.Parameters
open ParityMass ParityMass.Discrete
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : AddSubgroup E) [DiscreteTopology K]

theorem dense_tags {c : Schedule} (h : Large c (rank K)) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (x : E) (m : K)
    (dense : (2:ℝ)^(rank K-labels c (rank K)) < ratio K x s) :
    let n := rank K
    let b := labels c n
    Fintype.card (Tag K) ≤ 4 * 2 ^ b * (light K x m (2*(b*s^2)) t (threshold n)).card :=
  TrialEvents.tag_count _ _ ((dichotomy K h hs ht x m).resolve_left (not_le.mpr dense))

end CVP.Parameters
