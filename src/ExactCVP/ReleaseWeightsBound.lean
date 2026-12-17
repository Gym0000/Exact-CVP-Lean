import ExactCVP.ReleaseWeightsRejection

/-!
# One draw from approximated weights

The only random input is the full finite tape. First compare the draw with a
uniform ticket and then compare the two normalized laws. The intermediate
bound keeps the exact probability of exhausting all attempts.
-/

namespace CVPRelease.Weights

open Finset

variable {N b : ℕ} {A : Fin N → ℕ} {w : Fin N → ℝ} {ε : ℝ} {β : Type*}

/-- A test in the unit interval can be applied after the draw. This includes
the success probability of any subsequent procedure conditional on the index. -/
theorem draw_test_approx (hmass : 1 ≤ ∑ i, w i)
    (hclose : ∀ i, |(A i : ℝ) / 2 ^ b - w i| ≤ ε) (hsmall : N * ε ≤ 1 / 2)
    (fallback : Fin N) (r : ℕ) {f : Fin N → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    |mean (fun x : Tape (total A) r => f (draw A fallback x)) - weighted w f| ≤
      reject (total A) ^ r + N * ε := by
  have hA := total_pos hmass hclose hsmall
  exact (abs_sub_le _ (weighted (fun i => A i) f) _).trans <|
    add_le_add (draw_test_error hA fallback r hf) (normalized_test_error hmass hclose hsmall hf)

/-- The sharper event bound holds for every preimage, even if several indices
decode to the same payload or the fallback has weight zero. -/
theorem draw_event_error (hmass : 1 ≤ ∑ i, w i)
    (hclose : ∀ i, |(A i : ℝ) / 2 ^ b - w i| ≤ ε) (hsmall : N * ε ≤ 1 / 2)
    (fallback : Fin N) (r : ℕ) (decode : Fin N → β) (s : Set β) :
    |prob (fun x : Tape (total A) r => decode (draw A fallback x)) s - law w decode s| ≤
      1 / 2 ^ r + N * ε := by
  have hA := total_pos hmass hclose hsmall
  rw [← one_div_pow]
  exact (draw_test_approx hmass hclose hsmall fallback r (fun i => hit_mem s (decode i))).trans
    (add_le_add_left (reject_pow_le hA r) _)

/-- Positivity and the requested normalization bound. The unweakened bound
with coefficient one is available as `normalization`. -/
theorem normalization_error (hmass : 1 ≤ ∑ i, w i)
    (hclose : ∀ i, |(A i : ℝ) / 2 ^ b - w i| ≤ ε) (hsmall : N * ε ≤ 1 / 2)
    (decode : Fin N → β) :
    0 < ∑ i, A i ∧
      ∀ s : Set β, |law (fun i => A i) decode s - law w decode s| ≤ 2 * N * ε := by
  obtain ⟨hA, he⟩ := normalization hmass hclose hsmall decode
  refine ⟨(total_eq_sum A) ▸ hA, fun s => ?_⟩
  have hn := (abs_nonneg _).trans (he s)
  linarith [he s]

/-- The single-draw bound at the minimum block width `Nat.clog 2 (total A)`.
The error budget includes all rejected tapes, with no conditioning on success. -/
theorem draw_error (hmass : 1 ≤ ∑ i, w i)
    (hclose : ∀ i, |(A i : ℝ) / 2 ^ b - w i| ≤ ε) (hsmall : N * ε ≤ 1 / 2)
    (fallback : Fin N) (r : ℕ) (decode : Fin N → β) (s : Set β) :
    |prob (fun x : Tape (total A) r => decode (draw A fallback x)) s - law w decode s| ≤
      1 / 2 ^ r + 2 * N * ε := by
  have hn := (abs_nonneg _).trans ((normalization hmass hclose hsmall decode).2 s)
  exact (draw_event_error hmass hclose hsmall fallback r decode s).trans
    (add_le_add_right (by linarith) _)

/-- A counting version on the whole space of bit assignments. The local
decidability instance is needed only to write finite filters in this formula. -/
theorem draw_count_error (hmass : 1 ≤ ∑ i, w i)
    (hclose : ∀ i, |(A i : ℝ) / 2 ^ b - w i| ≤ ε) (hsmall : N * ε ≤ 1 / 2)
    (fallback : Fin N) (r : ℕ) (decode : Fin N → β) (s : Set β) [DecidablePred (· ∈ s)] :
    |(#{x : Tape (total A) r | decode (draw A fallback x) ∈ s} : ℝ) /
        2 ^ (Nat.clog 2 (total A) * r) -
      (∑ i with decode i ∈ s, w i) / (∑ i, w i)| ≤ 1 / 2 ^ r + 2 * N * ε := by
  have h := draw_error hmass hclose hsmall fallback r decode s
  rw [prob_eq_card, card_tape, law_eq_sum] at h
  push_cast at h
  exact h

end CVPRelease.Weights
