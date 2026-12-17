import Mathlib
import ExactCVP.ReleaseWeightsTape

/-!
# Finite Gaussian categorical sampling

* `finite_categorical` combines positivity, normalization and the single-draw
  event bound. `integer_categorical` accepts nonnegative weights in `ℤ`.
* `gaussian_categorical` derives the mass condition by subtracting the least
  squared score and compares the output with the original Gaussian law.
* `Pure.drawBits` uses one string of independent uniform bits. The exact law
  is `Pure.drawBits_law`, with the counts in `Pure.drawBits_count_law`. The
  supplied block sampler has the same law by `Pure.drawBits_prob_eq`.

All event comparisons are on decoded values, with no restriction on preimage
sizes. The fallback itself witnesses that the index type is nonempty.
-/

namespace CVPRelease.Weights

open Finset

variable {N b : ℕ} {A : Fin N → ℕ} {w : Fin N → ℝ} {ε : ℝ} {β : Type*}

/-- Simultaneous guarantees for every event on the payload space. Neither
the payloads nor the events need a decidable equality or membership test. -/
theorem finite_categorical (hw : ∀ i, 0 ≤ w i) (hmass : 1 ≤ ∑ i, w i)
    (hclose : ∀ i, |(A i : ℝ) / 2 ^ b - w i| ≤ ε) (hsmall : N * ε ≤ 1 / 2)
    (fallback : Fin N) (r : ℕ) (decode : Fin N → β) :
    0 < ∑ i, A i ∧ ∀ s : Set β,
      law w decode s ∈ Set.Icc (0 : ℝ) 1 ∧
      |law (fun i => A i) decode s - law w decode s| ≤ 2 * N * ε ∧
      |prob (fun bits : FlatTape (Pure.total A) r =>
          decode (Pure.drawBits A fallback bits)) s - law w decode s| ≤
        1 / 2 ^ r + 2 * N * ε := by
  obtain ⟨hA, he⟩ := normalization_error hmass hclose hsmall decode
  exact ⟨hA, fun s => ⟨law_mem hw (zero_lt_one.trans_le hmass) decode s, he s,
    Pure.drawBits_error hmass hclose hsmall fallback r decode s⟩⟩

/-- The executable weights corresponding to an integer input. -/
def natWeights (Z : Fin N → ℤ) (i : Fin N) : ℕ := (Z i).toNat

/-- Nonnegative integer input has exactly the same total after conversion. -/
theorem natWeights_total {Z : Fin N → ℤ} (hZ : ∀ i, 0 ≤ Z i) :
    (Pure.total (natWeights Z) : ℤ) = ∑ i, Z i := by
  rw [Pure.total_eq, total_eq_sum, Nat.cast_sum]
  exact sum_congr rfl fun i _ => Int.toNat_of_nonneg (hZ i)

/-- Version for a signed integer representation. Each conversion to a natural
is exact under the stated nonnegativity hypothesis. -/
theorem integer_categorical {Z : Fin N → ℤ} (hZ : ∀ i, 0 ≤ Z i)
    (hw : ∀ i, 0 ≤ w i) (hmass : 1 ≤ ∑ i, w i)
    (hclose : ∀ i, |(Z i : ℝ) / 2 ^ b - w i| ≤ ε) (hsmall : N * ε ≤ 1 / 2)
    (fallback : Fin N) (r : ℕ) (decode : Fin N → β) :
    0 < ∑ i, Z i ∧ ∀ s : Set β,
      law w decode s ∈ Set.Icc (0 : ℝ) 1 ∧
      |law (fun i => Z i) decode s - law w decode s| ≤ 2 * N * ε ∧
      |prob (fun bits : FlatTape (Pure.total (natWeights Z)) r =>
          decode (Pure.drawBits (natWeights Z) fallback bits)) s - law w decode s| ≤
        1 / 2 ^ r + 2 * N * ε := by
  have hc (i : Fin N) : (natWeights Z i : ℝ) = Z i := by
    rw [← Int.cast_natCast, natWeights, Int.toNat_of_nonneg (hZ i)]
  have hclose' : ∀ i, |(natWeights Z i : ℝ) / 2 ^ b - w i| ≤ ε := by
    intro i
    rw [hc]
    exact hclose i
  obtain ⟨hA, he⟩ := finite_categorical hw hmass hclose' hsmall fallback r decode
  constructor
  · rw [← natWeights_total hZ, Int.natCast_pos, Pure.total_eq, total_eq_sum]
    exact hA
  · simpa only [hc] using he

section Gaussian

/-- Least of the finitely many squared scores, with ties allowed. -/
noncomputable def minScore (hN : 0 < N) (score : Fin N → ℝ) : ℝ :=
  univ.inf' ⟨⟨0, hN⟩, mem_univ _⟩ score

/-- Gaussian weights for a squared score, with the scale in the exponent. -/
noncomputable def gaussian (scale : ℝ) (score : Fin N → ℝ) (i : Fin N) : ℝ :=
  Real.exp (-(scale * score i))

/-- Subtract the minimum before exponentiation so a minimizer has weight one. -/
noncomputable def shiftedGaussian (hN : 0 < N) (scale : ℝ) (score : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  Real.exp (-(scale * (score i - minScore hN score)))

theorem shiftedGaussian_mem (hN : 0 < N) {scale : ℝ} (hscale : 0 ≤ scale)
    (score : Fin N → ℝ) (i : Fin N) :
    shiftedGaussian hN scale score i ∈ Set.Ioc (0 : ℝ) 1 := by
  have hmin : minScore hN score ≤ score i := inf'_le score (mem_univ i)
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hscale (sub_nonneg.mpr hmin)))⟩

/-- A minimizer supplies the full unit of mass needed by normalization. -/
theorem shiftedGaussian_mass (hN : 0 < N) (scale : ℝ) (score : Fin N → ℝ) :
    1 ≤ ∑ i, shiftedGaussian hN scale score i := by
  obtain ⟨i, hi, hmin⟩ := exists_mem_eq_inf' (s := univ) ⟨⟨0, hN⟩, mem_univ _⟩ score
  have hone : shiftedGaussian hN scale score i = 1 := by
    simp [shiftedGaussian, minScore, hmin]
  exact hone.ge.trans (single_le_sum (f := shiftedGaussian hN scale score)
    (fun _ _ => Real.exp_nonneg _) hi)

/-- Shifting all scores rescales all weights by one common positive factor.
It leaves every decoded event probability unchanged. -/
theorem shiftedGaussian_law (hN : 0 < N) (scale : ℝ) (score : Fin N → ℝ)
    (decode : Fin N → β) (s : Set β) :
    law (shiftedGaussian hN scale score) decode s = law (gaussian scale score) decode s := by
  have h (i : Fin N) : shiftedGaussian hN scale score i =
      gaussian scale score i / Real.exp (-(scale * minScore hN score)) := by
    rw [shiftedGaussian, gaussian, ← Real.exp_sub]
    congr 1
    ring
  unfold law weighted
  simp only [h, div_mul_eq_mul_div, ← sum_div]
  exact div_div_div_cancel_right₀ (Real.exp_pos _).ne' _ _

/-- Approximate only the shifted weights. The comparison law uses the original
squared scores, and the event may identify any number of indices. -/
theorem gaussian_categorical (hN : 0 < N) {scale : ℝ} (hscale : 0 ≤ scale)
    (score : Fin N → ℝ)
    (hclose : ∀ i, |(A i : ℝ) / 2 ^ b - shiftedGaussian hN scale score i| ≤ ε)
    (hsmall : N * ε ≤ 1 / 2) (fallback : Fin N) (r : ℕ) (decode : Fin N → β) :
    0 < ∑ i, A i ∧ ∀ s : Set β,
      law (gaussian scale score) decode s ∈ Set.Icc (0 : ℝ) 1 ∧
      |law (fun i => A i) decode s - law (gaussian scale score) decode s| ≤ 2 * N * ε ∧
      |prob (fun bits : FlatTape (Pure.total A) r =>
          decode (Pure.drawBits A fallback bits)) s - law (gaussian scale score) decode s| ≤
        1 / 2 ^ r + 2 * N * ε := by
  have hw := fun i => (shiftedGaussian_mem hN hscale score i).1.le
  have hmass := shiftedGaussian_mass hN scale score
  simpa only [shiftedGaussian_law] using
    finite_categorical hw hmass hclose hsmall fallback r decode

end Gaussian

end CVPRelease.Weights
