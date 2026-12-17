import ExactCVP.ReleaseMixture
import ExactCVP.ReleaseIsometry
import ExactCVP.ReleaseWire
import ExactCVP.ReleaseRectBall
import ExactCVP.ReleaseRectResources

/-!
# Rectangular SVP direction law

* `computeQuery`, `prepare`, `program`, `serviceKernel` and `run` are the
  arithmetic, parameterized by the service and draws.
* `prepare_legal` and `forced_iff` relate the transmitted matrix and saved
  change to one real isometry, including every tied shortest vector.
* `readCoeff_eq_iff`, `readCoeff_unique` and `replies_success_mass` identify
  the decoded success event on the standalone machine exactly.
* `kernel_forces`, `directionLaw_lower` and `point_rank` use the public SVP
  specification. `points_exact` expands the point probability down to stored
  answers, including contributions from faulty executions.
* `rectangular_svp` fixes one cost witness for all ranks and all targets.
  `sampled_resources` gives a common per-query cap and `points_rank_ball`
  gives a public exponent for a whole ball.

The dependent uniform residue draw is a finite probability law. Implementing
that draw and linking a charged RAM caller are separate tasks.
-/

namespace CVPRelease.Rect

open GDD.External GDD.External.SD16 GDD.Prob CVP.Parameters CVP.FixedMoves
open LinftySVP.Algorithm (Program execute)

variable {m n p : ℕ} (A : Spec.Basis m n) (S : Program) (T : Cost)

/-- Analytical probability for a fixed multiplier and residue. This counts
all stored tuples giving the requested point. Neither the decoder nor the
arithmetic tests whether the tuple is shortest. -/
noncomputable def storedPointMass (x : Ambient m) (a : ℤ) (z : GFH.Residues n p) : ℝ :=
  match prepare A z with
  | none => 0
  | some (D, Q) =>
    eventProb (execute S (Spec.svpBits Q) (T n (Spec.svpBits Q).length + 1))
      {s | ∃ c : Coeff n, Spec.Stores s.mem (Spec.answer c) ∧
        point A (Forced.scale a (Forced.computeDecode D c)) = x}

theorem stateMass_point {x : Ambient m} (h0 : x ≠ 0) (a : ℤ) (z : GFH.Residues n p) :
    stateMass A S T z (Forced.scale a ⁻¹' {c | point A c = x}) =
      storedPointMass A S T x a z := by
  have hz : 0 ∉ Forced.scale a ⁻¹' {c | point A c = x} := by
    change ¬ point A (Forced.scale a 0) = x
    rw [Forced.scale_eq, smul_zero, point_zero]
    exact h0.symm
  unfold storedPointMass
  cases h : prepare A z with
  | none =>
    rw [stateMass, h]
    apply le_antisymm _ (eventProb_nonneg _ _)
    rw [← eventProb_empty (PMF.pure (0 : Coeff n))]
    apply eventProb_mono_support
    rintro c ⟨hc, hs⟩
    rw [PMF.support_pure, Set.mem_singleton_iff] at hs
    exact (hz (hs ▸ hc)).elim
  | some call =>
    obtain ⟨D, Q⟩ := call
    exact stateMass_accepted A S T h _ hz

/-- Exact success probability for a nonzero point. All candidates retain
their original weights, with no conditioning on primes or correct executions. -/
theorem points_exact (H : ℕ) {x : Ambient m} (h0 : x ≠ 0) :
    (points A S T H x).toReal =
      Range.binMean H fun i j =>
        Range.uniformMean fun t : Fin (2 ^ i) =>
          let q := Range.candidate i t
          let : NeZero q := ⟨(Mixture.candidate_pos i t).ne'⟩
          Range.signedMean j fun a (w : GFH.Residues n q) => storedPointMass A S T x a w := by
  rw [points_prob A S T H h0, trial_prob]
  apply congrArg (Range.binMean H)
  funext i j
  apply congrArg Range.uniformMean
  funext t
  let : NeZero (Range.candidate i t) := ⟨(Mixture.candidate_pos i t).ne'⟩
  apply congrArg (Range.signedMean j)
  funext a w
  exact stateMass_point A S T h0 a w

variable {S : Program} {ρ σ : ℝ} (hS : Spec.ExactSVP S ρ)

include hS in
/-- One observation schedule, selected before even the input shape, supplies
the legal calls, the forced law and the rank bound. The same state distribution
pays for time and sparse peak on every path and supplies the success event. -/
theorem rectangular_svp :
    ∃ T : Cost, HasRate T ρ ∧ HasRate (queryCap T) ρ ∧
      ∀ (r k : ℕ) (B : Spec.Basis r k) (hB : LinearIndependent ℚ B.col),
        Mixture.Forces (kernel B S T) (Isometry.basis B hB) ∧
        (∀ (q : ℕ) [NeZero q] (w : GFH.Residues k q) (C : Forced.IntMatrix k)
          (Q : Spec.Basis r k), prepare B w = some (C, Q) →
          0 < k ∧ LinearIndependent ℚ Q.col ∧
          Spec.Trial S (Spec.svpBits Q) (T k (Spec.svpBits Q).length) (fun _ => True)
            (fun u => ∃ v, Spec.Stores u (Spec.answer v) ∧ Spec.Shortest Q v) ∧
          (2 : ℝ) / 3 ≤ eventProb (replies S T Q) {v | Spec.Shortest Q v}) ∧
        ∀ H : ℕ, ∀ x ∈ lattice B, x ≠ 0 → Mixture.coeffCount (point B) x ≤ 2 ^ H →
          1 / (4718592 * ((H : ℝ) + 17) * (Range.binCount H : ℝ) ^ 2 *
            Mixture.coeffCount (point B) x) ≤
            eventProb (coefficients B S T H) {c | point B c = x} := by
  refine ⟨cost hS, cost_rate hS, solver_cap_rate hS, fun r k B hB => ?_⟩
  refine ⟨kernel_forces B hS hB, ?_, fun H _ hx h0 hH => point_rank B hS hB hx h0 H hH⟩
  intro q inst w C Q h
  obtain ⟨hn, _, _, hQ, _⟩ := prepare_legal B hB h
  exact ⟨hn, hQ, query_trial Q hS hn hQ, query_success Q hS hn hQ⟩

/-- Even two different certified rates for the same text give the same
trial. Each accepted call has already halted at the earlier observation. -/
theorem trial_independent (hA : LinearIndependent ℚ A.col) (hS' : Spec.ExactSVP S σ) (H : ℕ) :
    trial A S (cost hS) H = trial A S (cost hS') H := by
  rw [trial_eq_law, trial_eq_law]
  suffices he : kernel A S (cost hS) = kernel A S (cost hS') by rw [he]
  funext q inst w
  cases h : prepare A w with
  | none => rw [kernel_rejected A S _ h, kernel_rejected A S _ h]
  | some call =>
    obtain ⟨D, Q⟩ := call
    obtain ⟨hn, _, _, hQ, _⟩ := prepare_legal A hA h
    have he : states S (cost hS) Q = states S (cost hS') Q := by
      rcases le_total (cost hS n (Spec.svpBits Q).length)
          (cost hS' n (Spec.svpBits Q).length) with hle | hle
      · exact (states_later Q hS hn hQ (Nat.succ_le_succ hle)).symm
      · exact states_later Q hS' hn hQ (Nat.succ_le_succ hle)
    rw [kernel_accepted A S _ h, kernel_accepted A S _ h, he]

end CVPRelease.Rect
