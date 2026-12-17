import ExactCVP.ReleaseRepeat
import ExactCVP.ReleaseSigned
import ExactCVP.ReleaseTranscript
import ExactCVP.ReleaseAdaptiveLaw
import ExactCVP.ReleaseAdaptiveBoundary

/-!
# Adaptive signed block execution on one sparse RAM

* `Connectors` is the local deterministic implementation obligation.
  `move_of_runs` instantiates a library text at the actual caller PC.
* `record` and `physical` execute a legal tree using the register law of
  each placed loop. `Run.bounds` and `Path.cut` expose pathwise accounting.
* `Initial` is the independent implementation obligation for the initial
  uniform multiplier. `signed_block` includes the physical memory law,
  the explicit depth charge, success and resumption.
* `signed_joint` compares the ordered observations with the full solver
  transcript. `signed_minimum` includes a matching bounded history in
  the event measured at the live return, for every result including abort.
* `Consumer.one_call` and `Noisy.both_branches` check a destructive suffix,
  dirty scratch, a malformed reply and a genuinely supported abort.

The host's control logic for a general signed block and the generator of
the uniform multiplier remain separate hardware obligations.
-/

namespace CVPRelease.Adaptive

open LinftySVP.Algorithm CVPRelease.Flow
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open scoped ENNReal

variable {N : ℕ} {Z : Program} {T : ℕ → ℕ} {hN : 0 < N} {A B C : Edge N}
  {M : SignedHost A B C} {s : State} {initCost : Charge}
  {ρ : PMF (Draw (Walk.signedTrial hN A B C).bits)}
  {μ : PMF (Exit (Option (Coord N)))}

/-- Every point mass survives imposing the live endpoint and the entire
physical history, including compatibility with actual solver-state lists. -/
theorem history_mass (calls : Signed.Calls Z T) (h : SignedRun Z T hN A B C M s initCost ρ μ)
    (a : Option (Coord N)) :
    μ.toOuterMeasure {y | Endpoint M s (M.budget.trial initCost (signedDepth A B C)) y ∧
      History Z T hN A B C M ρ y ∧ M.output y = a} = Signed.law Z T hN A B C a := by
  rw [← signed_mass h]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext y
  exact ⟨fun hy => ⟨⟨hy.1.1, hy.1.2.2⟩, hy.2⟩,
    fun hy => ⟨⟨hy.1.1, signed_history calls h hy.2, hy.1.2⟩, hy.2⟩⟩

/-- One signed block, with one physical exit law for all results, the
joint success event, exact accounting witnesses and live resumption.
No condition is imposed on the multiplier or on prior replies beyond
the local invariants needed to run the next actual connector. -/
theorem signed_minimum (calls : Signed.Calls Z T) (sim : Connectors M Z T (signedK A B C))
    (initial : Initial M (Walk.signedTrial hN A B C) s initCost ρ) :
    let cap := M.budget.trial initCost (28 * height (encode A B C))
    let p := decode hN (minimum (encode A B C) 0)
    let checked := fun y => Endpoint M s cap y ∧ History Z T hN A B C M ρ y
    ∃ μ : PMF (Exit (Option (Coord N))),
      SignedRun Z T hN A B C M s initCost ρ μ ∧ Segment M.program s cap.ticks μ ∧
      μ.map Exit.value = Signed.law Z T hN A B C ∧ μ.map M.output = Signed.law Z T hN A B C ∧
      (∀ y ∈ μ.support, checked y) ∧
      (∀ a, μ.toOuterMeasure {y | checked y ∧ M.output y = a} = Signed.law Z T hN A B C a) ∧
      Walk.First A B C p ∧
      (2 : ℝ≥0∞) / 3 ≤ μ.toOuterMeasure {y | checked y ∧ M.output y = some p} ∧
      ∀ n ≥ cap.ticks, run M.program n s = μ.bind (fun y => run M.program (n-y.ticks) y.state) := by
  intro cap p checked
  obtain ⟨μ, h⟩ := execute_signed calls sim initial
  have mass (a : Option (Coord N)) :
      μ.toOuterMeasure {y | checked y ∧ M.output y = a} = Signed.law Z T hN A B C a := by
    simp only [checked, and_assoc]
    exact history_mass calls h a
  obtain ⟨first, hit⟩ := signed_hit calls h
  refine ⟨μ, h, h.physical, h.marginal, h.readLaw, fun y hy =>
    ⟨h.valid y hy, signed_history calls h hy⟩, mass, first, ?_, h.resume⟩
  rw [mass]
  exact hit.trans_eq (signed_mass h (some p))

/-- A single time function from a closed triangle solver suffices for
every signed input and every host satisfying the local path obligations. -/
theorem triangle_block {δ : ℝ} (hz : Spec.Triangle Z δ) :
    ∃ (T : ℕ → ℕ) (K : ℕ), 0 < K ∧
      (∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ)^((3 : ℝ) - δ)) ∧
      Signed.Calls Z T ∧
      ∀ {N : ℕ} (hN : 0 < N) (A B C : Edge N) (M : SignedHost A B C)
        (s : State) (initCost : Charge) (ρ : PMF (Draw (Walk.signedTrial hN A B C).bits)),
        Connectors M Z T (signedK A B C) → Initial M (Walk.signedTrial hN A B C) s initCost ρ →
        let p := decode hN (minimum (encode A B C) 0)
        ∃ μ, SignedRun Z T hN A B C M s initCost ρ μ ∧ Walk.First A B C p ∧
          (2 : ℝ≥0∞) / 3 ≤ μ.toOuterMeasure {y |
            (Endpoint M s (M.budget.trial initCost (signedDepth A B C)) y ∧
              History Z T hN A B C M ρ y) ∧ M.output y = some p} := by
  obtain ⟨T, K, pos, rate, calls⟩ := Signed.calls_of_triangle Z hz
  refine ⟨T, K, pos, rate, calls, ?_⟩
  intro N hN A B C M s initCost ρ sim initial p
  obtain ⟨μ, h, _, _, _, _, _, first, hit, _⟩ := signed_minimum calls sim initial
  exact ⟨μ, h, first, hit⟩

#print axioms Repeat.code
#print axioms Consumer.saveText
#print axioms Consumer.code
#print axioms Consumer.tree
#print axioms Noisy.guest
#print axioms Noisy.program
#print axioms move_of_runs
#print axioms record
#print axioms Path.cut
#print axioms physical
#print axioms execute_trial
#print axioms signed_block
#print axioms signed_abort
#print axioms signed_joint
#print axioms signed_history
#print axioms history_mass
#print axioms signed_minimum
#print axioms triangle_block
#print axioms Consumer.one_call
#print axioms Noisy.malformed
#print axioms Noisy.both_branches

end CVPRelease.Adaptive
