import ExactCVP.ReleaseMixture
import ExactCVP.ReleaseWeights
import ExactCVP.ReleaseResiduePadding

/-! # Direct SVP movement with bounded whole-word rejection

* `accepted` and `draw` consume `bitCount n p r` flat bits. The former keeps
  exhaustion explicit and the latter returns the zero vector on exhaustion.
* `digits_bijective` and `conditional_uniform` identify the accepted law.
  `accepted_prob_ge` bounds each vector's mass before conditioning.
* `draws` updates just the residue operation of `Mixture.exactDraws`.
  `law_ge` compares arbitrary events under the resulting `Mixture.run`.
* `paddedLaw_eq` permits using a single residue budget `r * (n * (H + 17))`
  for all moduli in the trial.
* `trial_ge` and `coefficients_ge` specialize the comparison to the rational
  SVP program. The geometric assumptions enter only in the rank bounds.
-/

namespace CVPRelease.Residue

open GDD.Lattice GDD.External GDD.External.SD16 GDD.Prob

variable {n : ℕ}

/-- The pointwise statement includes the padding atom. -/
theorem law_apply_ge (K : Mixture.Kernel n PMF) (H r : ℕ) (o : Option (Coeff n)) :
    (1 - (1 / 2 : ℝ) ^ r) * (Mixture.law K H o).toReal ≤ (law K H r o).toReal := by
  simpa only [eventProb_singleton] using law_ge K H r {o}

/-- The retained fraction is nonnegative even for zero attempts. -/
theorem factor_nonneg (r : ℕ) : 0 ≤ 1 - (1 / 2 : ℝ) ^ r :=
  sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))

/-- Transfer the forced-direction estimate to a finite residue tape. -/
theorem law_event_rank (K : Mixture.Kernel n PMF) (E₀ : Set (Coeff n)) (A : Basis n)
    (hK : Mixture.Forces K A) {x : E n} (hx : x ∈ A.points) (h0 : x ≠ 0)
    (H r : ℕ) (hH : Net.withinCount A x ≤ 2 ^ H) (hE : ∀ c, A.point c = x → c ∈ E₀) :
    (1 - (1 / 2 : ℝ) ^ r) /
      (4718592 * ((H : ℝ) + 17) * (Range.binCount H : ℝ) ^ 2 * Net.withinCount A x) ≤
      eventProb (law K H r) (some '' E₀) := by
  rw [div_eq_mul_one_div]
  exact (mul_le_mul_of_nonneg_left (Mixture.law_event_rank K E₀ A hK hx h0 H hH hE)
    (factor_nonneg r)).trans (law_ge K H r _)

variable (B : Forced.RatMatrix n) (S : Forced.Solver n)

/-- The same one-call program with the finite residue sampler. -/
noncomputable def trial (H r : ℕ) : PMF (Option (Coeff n)) :=
  Mixture.program (draws n r) B S H

/-- Return the zero coefficient for invalid bins. The residue fallback on
valid bins is handled earlier, before calling the direction kernel. -/
noncomputable def coefficients (H r : ℕ) : PMF (Coeff n) :=
  (trial B S H r).map Mixture.orZero

/-- The residue tape may be reserved before selecting the bins and modulus. -/
theorem paddedTrial_eq (H r : ℕ) :
    Mixture.program (paddedDraws n H r) B S H = trial B S H r :=
  paddedLaw_eq (Mixture.serviceKernel (Mixture.exactDraws n) B S) H r

/-- Comparison for the actual SVP program, valid for any service responses. -/
theorem trial_ge (H r : ℕ) (E₀ : Set (Option (Coeff n))) :
    (1 - (1 / 2 : ℝ) ^ r) * eventProb (Mixture.trial B S H) E₀ ≤
      eventProb (trial B S H r) E₀ :=
  law_ge (Mixture.serviceKernel (Mixture.exactDraws n) B S) H r E₀

/-- The same comparison after merging padding with the zero coefficient. -/
theorem coefficients_ge (H r : ℕ) (E₀ : Set (Coeff n)) :
    (1 - (1 / 2 : ℝ) ^ r) * eventProb (Mixture.coefficients B S H) E₀ ≤
      eventProb (coefficients B S H r) E₀ := by
  rw [Mixture.coefficients, coefficients, eventProb_map, eventProb_map]
  exact trial_ge B S H r _

/-- The direct movement estimate on the coefficient PMF. Every exact
shortest reply counts towards the original solver's reliability threshold. -/
theorem point_rank (hB : B.det ≠ 0) (hS : Forced.Reliable S) {x : E n}
    (hx : x ∈ (Basis.ofRat B hB).points) (h0 : x ≠ 0)
    (H r : ℕ) (hH : Net.withinCount (Basis.ofRat B hB) x ≤ 2 ^ H) :
    (1 - (1 / 2 : ℝ) ^ r) / (4718592 * ((H : ℝ) + 17) * (Range.binCount H : ℝ) ^ 2 *
      Net.withinCount (Basis.ofRat B hB) x) ≤
      eventProb (coefficients B S H r) {c | (Basis.ofRat B hB).point c = x} := by
  rw [div_eq_mul_one_div]
  exact (mul_le_mul_of_nonneg_left (Mixture.point_rank B hB S hS hx h0 H hH)
    (factor_nonneg r)).trans (coefficients_ge B S H r _)

end CVPRelease.Residue
