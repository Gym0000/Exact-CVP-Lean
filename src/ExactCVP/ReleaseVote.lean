import ReleaseSpec
import Mathlib
import ExactCVP.ReleaseVotePaths

/-!
# Uniform boosted bounded-error triangle decision

The solver and input are fixed across the independent trials. The truth bit
appears only in correctness statements. `triangle_uniform` retains the original
uniform time function and constant from `Spec.Triangle`. It also gives the
time bound for all the solver calls together. `triangle_error` states the
two kinds of decision error directly, for any later fuel allowance.
-/

namespace CVPRelease.Vote

open LinftySVP.Algorithm
open scoped ENNReal

noncomputable section

/-- Guarantees for all repetition counts and all precisions on a fixed input.
The same path law gives both the answer and the pathwise cost bounds. -/
structure DecisionGuarantee (P : Program) (x : List Bool) (T : ℕ)
    (ok : Memory → Prop) (b : Bool) : Prop where
  trial : Spec.Trial P x T ok (fun m => Spec.Stores m [b])
  singleError : error (trialBit P x T) b ≤ 1 / 3
  tail : ∀ L, error (repeated P x T L) b ≤ ((4 : ℝ≥0∞) / 3) ^ L / 2 ^ ((L + 1) / 2)
  boostedError : ∀ k, error (boosted P x T k) b ≤ 1 / 2 ^ k
  jointSuccess : ∀ k, 1 - 1 / 2 ^ k ≤ (paths P x T (repetitions k)).toOuterMeasure
    {ss | PathBounds P x T (repetitions k) ok ss ∧ pathVote (fun s => s.mem) ss = b}
  allPaths : ∀ L ss, ss ∈ (paths P x T L).support → PathBounds P x T L ok ss
  counter : ∀ L c, c ∈ (counts (trialBit P x T) L).support → c ≤ L
  stable : ∀ U, T ≤ U → trialBit P x U = trialBit P x T ∧
    (∀ L, paths P x U L = paths P x T L) ∧
    (∀ k, boosted P x U k = boosted P x T k)

theorem decision_guarantee {P : Program} {x : List Bool} {T : ℕ} {ok : Memory → Prop} {b : Bool}
    (h : Spec.Trial P x T ok (fun m => Spec.Stores m [b])) :
    DecisionGuarantee P x T ok b where
  trial := h
  singleError := trialBit_error h
  tail := repeated_tail h
  boostedError := boosted_error h
  jointSuccess := boosted_joint_success h
  allPaths := fun _ _ => all_paths h
  counter := fun L _ => counts_le _ L
  stable := fun _ le => ⟨trialBit_later h le, paths_later h le, boosted_later h le⟩

variable {n : ℕ} {A B C : Spec.Edge n} {Z : Program} {δ : ℝ}

/-- The witness in the solver's success event must be the same bit on every
successful execution. No uniqueness of the final memory is required. -/
theorem triangle_event {b : Bool} (hb : b = true ↔ Spec.Zero A B C) :
    (fun u => ∃ a : Bool, Spec.Stores u [a] ∧ (a = true ↔ Spec.Zero A B C)) =
      (fun u => Spec.Stores u [b]) := by
  funext u
  apply propext
  constructor
  · rintro ⟨a, ha, truth⟩
    have eq : a = b := Bool.eq_iff_iff.mpr (truth.trans hb.symm)
    exact eq ▸ ha
  · exact fun h => ⟨b, h, hb⟩

/-- The same `T` and `K` work for every bounded legal instance and every
precision. The scaled bound accounts for the sum of the solver charges. -/
theorem triangle_uniform (hz : Spec.Triangle Z δ) :
    ∃ (T : ℕ → ℕ) (K : ℕ), 0 < K ∧
      (∀ n : ℕ, 2 ≤ n → (T n : ℝ) ≤ K * (n : ℝ) ^ ((3 : ℝ) - δ)) ∧
      (∀ n k : ℕ, 2 ≤ n → ((repetitions k * T n : ℕ) : ℝ) ≤
        (repetitions k : ℝ) * K * (n : ℝ) ^ ((3 : ℝ) - δ)) ∧
      ∀ (n : ℕ) (A B C : Spec.Edge n), 2 ≤ n →
        Spec.Bounded A → Spec.Bounded B → Spec.Bounded C →
        ∃ b : Bool, (b = true ↔ Spec.Zero A B C) ∧
          DecisionGuarantee Z (Spec.zwtBits A B C) (T n) (fun _ => True) b := by
  obtain ⟨T, K, hK, rate, solve⟩ := hz
  refine ⟨T, K, hK, rate, ?_, ?_⟩
  · intro n k hn
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (rate n hn) (Nat.cast_nonneg _)
  · intro n A B C hn ha hb hc
    have trial := solve n A B C hn ha hb hc
    have truth : ∃ b : Bool, b = true ↔ Spec.Zero A B C := by
      by_cases h : Spec.Zero A B C
      · exact ⟨true, by simp [h]⟩
      · exact ⟨false, by simp [h]⟩
    obtain ⟨b, h⟩ := truth
    rw [triangle_event h] at trial
    exact ⟨b, h, decision_guarantee trial⟩

/-- Direct false-negative and false-positive bounds on the actual PMF.
The observation fuel is `U + 1` for any `U ≥ T n`. -/
theorem triangle_error (hz : Spec.Triangle Z δ) :
    ∃ (T : ℕ → ℕ) (K : ℕ), 0 < K ∧
      (∀ n : ℕ, 2 ≤ n → (T n : ℝ) ≤ K * (n : ℝ) ^ ((3 : ℝ) - δ)) ∧
      ∀ (n : ℕ) (A B C : Spec.Edge n), 2 ≤ n →
        Spec.Bounded A → Spec.Bounded B → Spec.Bounded C →
        ∀ U k : ℕ, T n ≤ U →
          (Spec.Zero A B C → boosted Z (Spec.zwtBits A B C) U k false ≤ 1 / 2 ^ k) ∧
          (¬ Spec.Zero A B C → boosted Z (Spec.zwtBits A B C) U k true ≤ 1 / 2 ^ k) := by
  obtain ⟨T, K, hK, rate, _, solve⟩ := triangle_uniform hz
  refine ⟨T, K, hK, rate, ?_⟩
  intro n A B C hn ha hb hc U k le
  obtain ⟨b, truth, cert⟩ := solve n A B C hn ha hb hc
  rw [(cert.stable U le).2.2 k]
  have he := cert.boostedError k
  constructor
  · intro yes
    rw [truth.mpr yes] at he
    exact he
  · intro no
    rw [Bool.eq_false_of_not_eq_true (mt truth.mp no)] at he
    exact he

end

#print axioms decision_guarantee
#print axioms triangle_uniform
#print axioms triangle_error

end CVPRelease.Vote
