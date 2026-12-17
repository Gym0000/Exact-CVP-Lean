import ExactCVP.ReleaseForced
import ExactCVP.ReleaseRange
import GDD.Prob.Product
import ExactCVP.ReleaseMixtureBound
import ExactCVP.ReleaseMixtureMass
import ExactCVP.ReleaseMixtureWitness

/-! # One weak-net direction trial

* `program` gives the control flow. `trial` is its exact PMF, with explicit padding
  failure, and `coefficients` maps this failure to zero.
* `service_branch` identifies the actual signed program law for every positive
  modulus. `trial_prob` expands all draws and `analysis_le_law` justifies ignoring
  composite contributions in the lower bound.
* `law_padding`, `candidate_prob`, `residue_prob` and `signedCandidate_prob` give
  the exact padding and conditional draw probabilities.
* `law_event_rank` and `law_coeff_rank` use an arbitrary basis and direction kernel.
  `forces_of_forced_mass` accepts a lower bound by the mass of exact replies.
* `SameNorm.image_rank` and `SameNorm.forced_mass` transfer the count and the
  shortest-reply argument to images in a different ambient dimension.
* `trial_point_rank` and `point_rank` give the rational-basis bound under the two
  failure conventions. The packing versions use one exponent for the whole ball.
-/

namespace CVPRelease.Mixture

open GDD.Lattice GDD.External GDD.External.SD16 GDD.Prob

variable {n : ℕ} (B : Forced.RatMatrix n) (hB : B.det ≠ 0)
  (S : Forced.Solver n) (hS : Forced.Reliable S)

/-- Every accepted pivot makes the same single call at any positive modulus. -/
theorem serviceKernel_accepted {p : ℕ} [NeZero p] {z : GFH.Residues n p}
    {D : Forced.IntMatrix n} {Q : Forced.RatMatrix n} (h : Forced.prepare B z = some (D, Q)) :
    serviceKernel (exactDraws n) B S p z = (S Q).map (Forced.computeDecode D) := by
  rw [serviceKernel_eq, Forced.program, h]

/-- Rejection is independent of the service. -/
theorem serviceKernel_rejected {p : ℕ} [NeZero p] {z : GFH.Residues n p}
    (h : Forced.prepare B z = none) :
    serviceKernel (exactDraws n) B S p z = PMF.pure 0 := by
  rw [serviceKernel_eq, Forced.program, h]
  rfl

/-- Exact probability of returning a coefficient in an arbitrary set, expanded
down to the program calls. Every candidate contributes its full signed mean. -/
theorem trial_prob (H : ℕ) (E₀ : Set (Coeff n)) :
    eventProb (trial B S H) (some '' E₀) =
      Range.binMean H fun i j =>
        Range.uniformMean fun t : Fin (2 ^ i) =>
          let p := Range.candidate i t
          let : NeZero p := ⟨(candidate_pos i t).ne'⟩
          Range.signedMean j fun a (z : GFH.Residues n p) =>
            eventProb (Forced.program B z PMF.pure PMF.map S) (Forced.scale a ⁻¹' E₀) := by
  change eventProb (law (serviceKernel (exactDraws n) B S) H) _ = _
  rw [law_prob, Range.rangeMean]
  apply congrArg (Range.binMean H)
  funext i j
  unfold Range.modulusMean
  apply congrArg Range.uniformMean
  funext t
  let : NeZero (Range.candidate i t) := ⟨(candidate_pos i t).ne'⟩
  rw [branchMass_eq, branch_prob]
  rfl

/-- The two failure conventions assign identical mass to every event excluding zero. -/
theorem coefficients_prob (H : ℕ) (E₀ : Set (Coeff n)) (h0 : 0 ∉ E₀) :
    eventProb (coefficients B S H) E₀ = eventProb (trial B S H) (some '' E₀) := by
  rw [coefficients, eventProb_map]
  apply congrArg (eventProb _)
  ext o
  cases o with
  | none =>
    change (0 : Coeff n) ∈ E₀ ↔ none ∈ some '' E₀
    simp [h0]
  | some c => simp [orZero]

include hS

/-- A kernel need only preserve the mass of exact replies on forced residues.
This permits changing its behavior on every other input. -/
theorem forces_of_forced_mass (K : Kernel n PMF)
    (hMass : ∀ {p : ℕ} [Fact p.Prime] {r : ℝ} {y : Direction n}
      {z : GFH.Residues n p} {D : Forced.IntMatrix n},
      kernelChange z = some D → Net.Forced (Basis.ofRat B hB) r y z →
      eventProb (S (Forced.query B D)) (Forced.exactReplies (Forced.query B D)) ≤
        eventProb (K p z) {y.val}) :
    Forces K (Basis.ofRat B hB) := by
  intro p inst r y z hf
  obtain ⟨D, hD⟩ := kernelChange_exists_of_prime z
  obtain ⟨hQ, _⟩ := Forced.query_legal hB hD
  exact (hS _ hQ).trans (hMass hD hf)

/-- The concrete program satisfies the geometric contract with just the
per-query reliability assumption on the fixed service. -/
theorem service_forces :
    Forces (serviceKernel (exactDraws n) B S) (Basis.ofRat B hB) := by
  apply forces_of_forced_mass B hB S hS
  intro p inst r y z D hD hf
  rw [serviceKernel_eq, Forced.program_output]
  exact Forced.forced_mass S B hB hD hf

variable {x : E n}

/-- The returned coefficient represents the specified nonzero rational-lattice
point with probability at least the reciprocal rank bound. -/
theorem trial_point_rank (hx : x ∈ (Basis.ofRat B hB).points) (h0 : x ≠ 0)
    (H : ℕ) (hH : Net.withinCount (Basis.ofRat B hB) x ≤ 2 ^ H) :
    1 / (4718592 * ((H : ℝ) + 17) * (Range.binCount H : ℝ) ^ 2 *
      Net.withinCount (Basis.ofRat B hB) x) ≤
      eventProb (trial B S H) (some '' {c | (Basis.ofRat B hB).point c = x}) :=
  law_point_rank _ _ (service_forces B hB S hS) hx h0 H hH

/-- The rank bound directly on the coefficient PMF with zero as fallback. -/
theorem point_rank (hx : x ∈ (Basis.ofRat B hB).points) (h0 : x ≠ 0)
    (H : ℕ) (hH : Net.withinCount (Basis.ofRat B hB) x ≤ 2 ^ H) :
    1 / (4718592 * ((H : ℝ) + 17) * (Range.binCount H : ℝ) ^ 2 *
      Net.withinCount (Basis.ofRat B hB) x) ≤
      eventProb (coefficients B S H) {c | (Basis.ofRat B hB).point c = x} := by
  rw [coefficients_prob B S H _ (by simpa only [Set.mem_ofPred_eq, Basis.point_zero] using h0.symm)]
  exact trial_point_rank B hB S hS hx h0 H hH

/-- A singleton version in integer coordinates. -/
theorem trial_coeff_rank (c : Coeff n) (hc : c ≠ 0)
    (H : ℕ) (hH : Net.withinCount (Basis.ofRat B hB) ((Basis.ofRat B hB).point c) ≤ 2 ^ H) :
    1 / (4718592 * ((H : ℝ) + 17) * (Range.binCount H : ℝ) ^ 2 *
      Net.withinCount (Basis.ofRat B hB) ((Basis.ofRat B hB).point c)) ≤
      (trial B S H (some c)).toReal :=
  law_coeff_rank _ _ (service_forces B hB S hS) c hc H hH

/-- Packing supplies a common choice of both word widths for every nonzero
target in the closed ball of radius `U`. -/
theorem trial_point_rank_packing {U ell : ℝ} (b : ℕ)
    (hell : 0 < ell) (hmin : ell ≤ firstMinimum (Basis.ofRat B hB).points)
    (hb : 1 + 2 * U / ell ≤ (2 : ℝ) ^ b)
    (hx : x ∈ (Basis.ofRat B hB).points) (h0 : x ≠ 0) (hU : ‖x‖ ≤ U) :
    1 / (4718592 * (((n * b : ℕ) : ℝ) + 17) * (Range.binCount (n * b) : ℝ) ^ 2 *
      Net.withinCount (Basis.ofRat B hB) x) ≤
      eventProb (trial B S (n * b)) (some '' {c | (Basis.ofRat B hB).point c = x}) :=
  trial_point_rank B hB S hS hx h0 (n * b) (Range.withinCount_packing _ hell hmin hb x hU)

/-- The packing bound with zero as the common failure value. -/
theorem point_rank_packing {U ell : ℝ} (b : ℕ)
    (hell : 0 < ell) (hmin : ell ≤ firstMinimum (Basis.ofRat B hB).points)
    (hb : 1 + 2 * U / ell ≤ (2 : ℝ) ^ b)
    (hx : x ∈ (Basis.ofRat B hB).points) (h0 : x ≠ 0) (hU : ‖x‖ ≤ U) :
    1 / (4718592 * (((n * b : ℕ) : ℝ) + 17) * (Range.binCount (n * b) : ℝ) ^ 2 *
      Net.withinCount (Basis.ofRat B hB) x) ≤
      eventProb (coefficients B S (n * b)) {c | (Basis.ofRat B hB).point c = x} :=
  point_rank B hB S hS hx h0 (n * b) (Range.withinCount_packing _ hell hmin hb x hU)

end CVPRelease.Mixture
