import ReleaseSpec
import Mathlib

/-!
# One decision from the final RAM state

The executable observer uses two fixed addresses, even on an error path.
The law is the pushforward of the same execution used in `Spec.Trial`.
The parameter `T` always means a cost bound, so the fuel is `T + 1`.
-/

namespace CVPRelease.Vote

open LinftySVP.Algorithm
open scoped ENNReal

/-- On any malformed one-bit reply default to false. -/
def observeCells (header tag : ℤ) : Bool := decide (header = 1 ∧ tag = 2)

/-- Use the memory's lookup function directly. This keeps the executable code
independent of the proof fields carried by the sparse memory type. -/
def observe (mem : ℕ → ℤ) : Bool := observeCells (mem 0) (mem 1)

theorem observe_congr {m m' : ℕ → ℤ} (h0 : m 0 = m' 0) (h1 : m 1 = m' 1) :
    observe m = observe m' := by
  rw [observe, observe, h0, h1]

theorem observe_true_iff (m : ℕ → ℤ) : observe m = true ↔ m 0 = 1 ∧ m 1 = 2 := by
  simp [observe, observeCells]

theorem observe_stores {m : Memory} {b : Bool} (h : Spec.Stores m [b]) :
    observe m = b := by
  have len := congrArg List.length h.2
  simp only [readBits, List.length_ofFn, List.length_cons, List.length_nil] at len
  have head : m 0 = 1 := by omega
  have hb := h.2
  simp [readBits, head] at hb
  simpa [observe, observeCells, head] using hb

/-- The point mass at the opposite bit is the entire error probability. -/
noncomputable def error (p : PMF Bool) (b : Bool) : ℝ≥0∞ := p (!b)

theorem error_eq_event (p : PMF Bool) (b : Bool) :
    error p b = p.toOuterMeasure {a | a ≠ b} := by
  have h : {a | a ≠ b} = {(!b)} := by
    ext a
    cases a <;> cases b <;> decide
  rw [h, PMF.toOuterMeasure_apply_singleton]
  rfl

theorem success_add_error (p : PMF Bool) (b : Bool) :
    p b + error p b = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at h
  cases b <;> simpa [error, add_comm] using h

/-- The probability law of the actual answer, including all malformed replies. -/
noncomputable def trialBit (P : Program) (x : List Bool) (T : ℕ) : PMF Bool :=
  (execute P x (T + 1)).map (fun s => observe s.mem)

variable {P : Program} {x : List Bool} {T U : ℕ} {ok correct : Memory → Prop} {b : Bool}

theorem execute_later (h : Spec.Trial P x T ok correct) (le : T ≤ U) :
    execute P x (U + 1) = execute P x (T + 1) :=
  run_fuel_independent P (init (loadBits x)) (Nat.succ_le_succ le)
    (fun s hs => (h.1 s hs).1)

theorem trialBit_later (h : Spec.Trial P x T ok correct) (le : T ≤ U) :
    trialBit P x U = trialBit P x T := by
  rw [trialBit, trialBit, execute_later h le]

theorem trialBit_success (h : Spec.Trial P x T ok (fun m => Spec.Stores m [b])) :
    (2 : ℝ≥0∞) / 3 ≤ trialBit P x T b := by
  rw [← PMF.toOuterMeasure_apply_singleton, trialBit, PMF.toOuterMeasure_map_apply]
  exact h.2.trans ((execute P x (T + 1)).toOuterMeasure.mono fun _ hs => observe_stores hs)

theorem trialBit_error (h : Spec.Trial P x T ok (fun m => Spec.Stores m [b])) :
    error (trialBit P x T) b ≤ 1 / 3 := by
  have hs := trialBit_success h
  have he := success_add_error (trialBit P x T) b
  have ht := (trialBit P x T).apply_ne_top
  unfold error at *
  rw [← ENNReal.toReal_le_toReal (ht _) (by finiteness)]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (ht _)] at hs
  have e := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add (ht _) (ht _)] at e
  norm_num [ENNReal.toReal_div] at hs e ⊢
  linarith

#print axioms observeCells
#print axioms observe
#print axioms trialBit_error
end CVPRelease.Vote
