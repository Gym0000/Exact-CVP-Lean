import ExactCVP.ReleaseRectGeometry
import ExactCVP.ReleaseRectExecution

/-!
# The direction law of one fixed standalone program

The service here is the pushforward of `execute`. The exact draws are PMF
semantics. In particular the distribution for a residue vector depends on
the sampled positive modulus. No finite-bit residue generator is assumed.
-/

noncomputable section
namespace CVPRelease.Rect

open GDD.Lattice GDD.External GDD.External.SD16 GDD.Prob CVP.Parameters
open LinftySVP.Algorithm (Program)

variable {m n p : ℕ} (A : Spec.Basis m n) (S : Program) (T : Cost)
  {z : GFH.Residues n p} {D : Forced.IntMatrix n} {Q : Spec.Basis m n}

/-- Conditional coefficient law, prior to scaling, using a single instruction list. -/
def kernel : Mixture.Kernel n PMF :=
  serviceKernel A (Mixture.exactDraws n) (replies S T)

/-- The service's actual final memory supplies every accepted reply. -/
theorem kernel_accepted [NeZero p] (h : prepare A z = some (D, Q)) :
    kernel A S T p z = (states S T Q).map fun s => Forced.computeDecode D (readCoeff n s.mem) := by
  rw [kernel, serviceKernel_accepted A _ _ h]
  change ((replies S T Q).map (Forced.computeDecode D)) = _
  rw [replies, PMF.map_comp]
  rfl

theorem kernel_rejected [NeZero p] (h : prepare A z = none) :
    kernel A S T p z = PMF.pure 0 :=
  serviceKernel_rejected A (Mixture.exactDraws n) (replies S T) h

/-- Even a faulty output that produces a nonzero result gives a primitive
direction with positive first nonzero coordinate. -/
theorem kernel_canonical [NeZero p] (v : Coeff n) (hv : v ∈ (kernel A S T p z).support)
    (hne : v ≠ 0) : IsPrimitive v ∧ IsCanonical v := by
  cases h : prepare A z with
  | none =>
    rw [kernel_rejected A S T h, PMF.support_pure] at hv
    exact (hne hv).elim
  | some call =>
    obtain ⟨C, B⟩ := call
    rw [kernel_accepted A S T h, Forced.computeDecode_eq, PMF.mem_support_map_iff] at hv
    obtain ⟨s, _, rfl⟩ := hv
    have hc : C.mulVec (readCoeff n s.mem) ≠ 0 := by
      intro he
      exact hne (by rw [Forced.decode, he, Forced.coreCoords_zero])
    exact ⟨(coreCoords_spec hc).1, (coreCoords_spec hc).2.1⟩

/-- Probability for one fixed residue, expressed using only the saved request
and the state distribution. The rejection branch preserves the mass of zero. -/
def stateMass (z : GFH.Residues n p) (E₀ : Set (Coeff n)) : ℝ :=
  match prepare A z with
  | none => eventProb (PMF.pure 0) E₀
  | some (C, B) =>
    eventProb (states S T B) {s | Forced.computeDecode C (readCoeff n s.mem) ∈ E₀}

theorem kernel_prob [NeZero p] (z : GFH.Residues n p) (E₀ : Set (Coeff n)) :
    eventProb (kernel A S T p z) E₀ = stateMass A S T z E₀ := by
  unfold stateMass
  cases h : prepare A z with
  | none => rw [kernel_rejected A S T h]
  | some call =>
    obtain ⟨C, B⟩ := call
    rw [kernel_accepted A S T h, eventProb_map]
    rfl

/-- On events excluding zero this is exactly the probability of storing a
canonical answer that decodes into the event, with no shortestness filter. -/
theorem stateMass_accepted (h : prepare A z = some (D, Q))
    (E₀ : Set (Coeff n)) (h0 : 0 ∉ E₀) :
    stateMass A S T z E₀ = eventProb (states S T Q)
      {s | ∃ v, Spec.Stores s.mem (Spec.answer v) ∧ Forced.computeDecode D v ∈ E₀} := by
  rw [stateMass, h]
  apply congrArg (eventProb (states S T Q))
  ext s
  apply readCoeff_iff (P := fun v => Forced.computeDecode D v ∈ E₀)
  rwa [Forced.computeDecode_eq, Forced.decode_zero]

/-- Uniform averaging over all residues, before multiplication by a signed word. -/
def directionLaw (p : ℕ) [NeZero p] : PMF (Coeff n) :=
  (Forced.uniformResidues n p).bind (kernel A S T p)

theorem directionLaw_prob (p : ℕ) [NeZero p] (E₀ : Set (Coeff n)) :
    eventProb (directionLaw A S T p) E₀ =
      Range.uniformMean fun z : GFH.Residues n p => stateMass A S T z E₀ := by
  change eventProb ((Mixture.uniform (GFH.Residues n p)).bind _) _ = _
  rw [Mixture.uniform_bind_prob]
  exact congrArg Range.uniformMean (funext fun z => kernel_prob A S T z E₀)

/-- One full trial of the arithmetic with the exact distribution of the draws. -/
def trial (H : ℕ) : PMF (Option (Coeff n)) :=
  run A (Mixture.exactDraws n) (replies S T) H

theorem trial_eq_law (H : ℕ) :
    trial A S T H = Mixture.law (kernel A S T) H := rfl

/-- The signed branch is the independent product of the two laws at this modulus. -/
theorem branch_eq (p : ℕ) [NeZero p] (j : ℕ) :
    Mixture.branch (Mixture.exactDraws n) (kernel A S T) j p =
      Forced.signed (directionLaw A S T p)
        (((Mixture.exactDraws n).signedWord j).map (Range.signedCandidate j)) :=
  Mixture.branch_eq_signed _ _ _

/-- Full probability identity including both padded draws, all offsets,
all signs and every residue at every candidate, prime or composite. -/
theorem trial_prob (H : ℕ) (E₀ : Set (Coeff n)) :
    eventProb (trial A S T H) (some '' E₀) =
      Range.binMean H fun i j =>
        Range.uniformMean fun t : Fin (2 ^ i) =>
          let q := Range.candidate i t
          let : NeZero q := ⟨(Mixture.candidate_pos i t).ne'⟩
          Range.signedMean j fun a (w : GFH.Residues n q) =>
            stateMass A S T w (Forced.scale a ⁻¹' E₀) := by
  rw [trial_eq_law, Mixture.law_prob, Range.rangeMean]
  apply congrArg (Range.binMean H)
  funext i j
  unfold Range.modulusMean
  apply congrArg Range.uniformMean
  funext t
  let : NeZero (Range.candidate i t) := ⟨(Mixture.candidate_pos i t).ne'⟩
  rw [Mixture.branchMass_eq, Mixture.branch_prob]
  apply congrArg (Range.signedMean j)
  funext a w
  exact kernel_prob A S T w _

/-- Padding is the only way to return `none`. -/
theorem trial_padding (H : ℕ) :
    (trial A S T H none).toReal = 1 - ((H : ℝ) + 1) ^ 2 / (Range.binCount H : ℝ) ^ 2 :=
  Mixture.law_padding (kernel A S T) H

variable {S : Program} {ρ : ℝ} (hS : Spec.ExactSVP S ρ) (hA : LinearIndependent ℚ A.col)

include hA in
/-- Each accepted call enjoys the solver's exact-reply guarantee on the
real state law, with the same budget for time and peak on every path. -/
theorem accepted_call [NeZero p] (h : prepare A z = some (D, Q)) :
    ((2 : ℝ) / 3 ≤ eventProb (replies S (cost hS) Q) {v | Spec.Shortest Q v}) ∧
      ∀ s ∈ (states S (cost hS) Q).support, s.halted = true ∧
        s.time ≤ cost hS n (Spec.svpBits Q).length ∧ s.peak ≤ cost hS n (Spec.svpBits Q).length := by
  obtain ⟨hn, _, _, hQ, _⟩ := prepare_legal A hA h
  exact ⟨query_success Q hS hn hQ, query_resources Q hS hn hQ⟩

/-- No additional reliability, support, tie-breaking or independence premise
on the solver is needed to obtain the geometric contract. -/
theorem kernel_forces :
    Mixture.Forces (kernel A S (cost hS)) (Isometry.basis A hA) := by
  apply service_forces A hA
  intro q inst w C B h
  exact (accepted_call A hS hA h).1

/-- The uniform residue direction estimate in intrinsic dimension. -/
theorem directionLaw_lower [Fact p.Prime] (r : ℝ) (y : Direction n)
    (hr : firstMinimum (Isometry.basis A hA).points ≤ r)
    (hp : 32768 * Net.need (Isometry.basis A hA) r ≤ p)
    (hy : y ∈ directionBall (Isometry.basis A hA) r) :
    1 / (3 * (p : ℝ)) ≤ eventProb (directionLaw A S (cost hS) p) {y.val} := by
  have hn := Mixture.rank_pos_of_ne_zero
    ((point_ne_zero_iff (Isometry.basis A hA) _).mpr (primitive_ne_zero y.property.1))
  rw [directionLaw_prob]
  apply Net.noisy_direction _ r y hn hr hp hy
  · intro w
    rw [← kernel_prob]
    exact eventProb_nonneg _ _
  · intro w hf
    rw [← kernel_prob]
    exact kernel_forces A hS hA p r y w hf

end CVPRelease.Rect
