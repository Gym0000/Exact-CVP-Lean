import ExactCVP.ReleaseDecode
import ExactCVP.ReleaseProjector
import ExactCVP.ReleaseShortBits
import ExactCVP.ReleaseFlow
import ExactCVP.ReleaseSVPBoostWidths
import ExactCVP.ReleaseSVPBoostCheck
import ExactCVP.ReleaseSVPBoostLink
import ExactCVP.ReleaseSVPBoostPhysicalBoundary

/-!
# Finite SVP amplification for projected columns

* `select` compares decoded nonzero coefficients and a shortest unit
  tuple using `Exact.point`, `Exact.dot` and integer cross products.
  `select_spec` proves provenance and minimality on every tape.
  `select_safe` gives point nonzeroness, the first-column comparison,
  per-word bounds and the full tagged answer cap on the same tape.
* `amplify` uses the actual one-trial kernel at fuel T+1. The ordered
  tape retains every rejection. `miss_power` is an equality and
  `output_error_exact` accounts for success from the fallback alone.
* `Plan.run` binds fresh tapes at full-column queries with arbitrary
  history-dependent continuations. `Plan.conditional_miss` allows any
  prior-history event. `Plan.all_hits` gives the simultaneous guarantee.
* `greedy_safe` compares a projected winner with the original squared
  Gram–Schmidt length. `checkPlan` checks all proper cuts with early exit.
  `check_uniform` relates the verdict to geometric factor-two HKZ.
* `physical` and `physical_ask` expose the in-place calls in a single host.
  The program `code` saves the input pointer and unrolls k returning calls.
  Selection is a verified arithmetic customer of the return observations.
  Costs of the code cover the calls, save and reload instructions.
-/

namespace CVPRelease.SVPBoost

open Spec (Basis Coeff Shortest svpBits)
open Guest CVPRelease.Flow
open LinftySVP.Algorithm (Program State bits)
open CVP.Parameters (Cost HasRate)
open scoped ENNReal

variable {m n T k : ℕ} {S : Program} {Q : Basis m n}

/-- The joint law, resource and amplification guarantees for a single
rectangular basis, simultaneously for every finite repetition count. -/
structure Amplified (S : Program) (Q : Basis m n) (T : ℕ) (pos : 0 < n) : Prop where
  trial : Trial S Q T
  fallbackColumn : ∀ tie, ∃ j, fallback Q pos tie = unit j
  everyTape : ∀ tie xs, Minimum Q (fallback Q pos tie) xs (select Q pos tie xs) ∧
    Safe Q pos (select Q pos tie xs)
  finite : ∀ k, (tapes S Q T k).support.Finite
  product : ∀ k xs, tapes S Q T k xs = if xs.length = k then
    (xs.map (Decode.kernel S (svpBits Q) T n)).prod else 0
  actual : ∀ k, (paths S Q T k).map (List.map (decoded Q)) = tapes S Q T k
  resources : ∀ k ss, ss ∈ (paths S Q T k).support → Costs S Q T k ss
  rawWidths : ∀ k xs, xs ∈ (tapes S Q T k).support → ∀ z, some z ∈ xs →
    (∑ j, (2 * bits (z j) + 2)) + 1 ≤ (svpBits Q).length ^ 2
  misses : ∀ k, (tapes S Q T k).toOuterMeasure {xs | ¬ Hit Q xs} ≤ ((1 : ℝ≥0∞) / 3) ^ k
  failure : ∀ k tie, (output S Q T k pos tie).toOuterMeasure
    {z | ¬ Shortest Q z} ≤ ((1 : ℝ≥0∞) / 3) ^ k
  jointSuccess : ∀ k tie, 1 - error k ≤ (paths S Q T k).toOuterMeasure {ss |
    let xs := ss.map (decoded Q)
    let z := select Q pos tie xs
    Costs S Q T k ss ∧ Hit Q xs ∧ Safe Q pos z ∧ Shortest Q z}

theorem amplify (pos : 0 < n) (hQ : LinearIndependent ℚ Q.col)
    (sol : Spec.Trial S (svpBits Q) T (fun _ => True)
      (fun u => ∃ z, Spec.Stores u (Spec.answer z) ∧ Shortest Q z)) :
    Amplified S Q T pos where
  trial := sol
  fallbackColumn := fun tie => (fallback_spec Q pos tie).1
  everyTape := fun tie xs => ⟨select_spec Q pos tie xs, select_safe Q pos tie hQ xs⟩
  finite := fun k => tapes_finite S Q T k pos
  product := fun _ xs => tapes_mass xs
  actual := fun _ => paths_map
  resources := fun _ _ => path_costs sol
  rawWidths := fun _ _ hx _ hz => tape_widths pos hx hz
  misses := miss_le pos hQ sol
  failure := output_error pos hQ sol
  jointSuccess := paths_success pos hQ sol

/-- One shared cost function covers all ranks and input lengths. Both
adaptive bounds use the same concrete run law, including early stops. -/
theorem release {ρ : ℝ} (solver : Spec.ExactSVP S ρ) :
    ∃ τ : Cost, HasRate τ ρ ∧
      (∀ (m n : ℕ) (Q : Basis m n) (pos : 0 < n), LinearIndependent ℚ Q.col →
        Amplified S Q (τ n (svpBits Q).length) pos) ∧
      ∀ (α : Type) (u k : ℕ) (p : Plan α u),
        (p.run S τ k).support.Finite ∧
        (p.run S τ k).toOuterMeasure (Fails Record.hit) ≤ (u : ℝ≥0∞) * error k ∧
        (p.run S τ k).toOuterMeasure (Fails Record.optimal) ≤ (u : ℝ≥0∞) * error k ∧
        1 - (u : ℝ≥0∞) * error k ≤ (p.run S τ k).toOuterMeasure {v |
          v.1.length ≤ u ∧ All (Record.valid S τ k) v ∧ All Record.hit v ∧ All Record.optimal v} := by
  obtain ⟨τ, rate, solve⟩ := solver
  refine ⟨τ, rate, fun m n Q pos full => amplify pos full (solve m n Q pos full), ?_⟩
  intro α u k p
  have h : p.Honest S τ k := by
    apply Plan.honest_of_uniform
    intro q full
    rw [Query.Honest, Query.budget_eq]
    exact solve _ _ _ q.pos full
  exact ⟨p.finite S τ k, p.union_bound h, p.nonshortest_le h, p.all_hits h⟩

/-- One placed segment for the entire finite batch, including the cases
of zero trials, all rejected trials and all decoded zeros. `Run.selected_words`
locates the actual stores whenever the winner is taken from a reply. -/
theorem physical {H : Program} {s : State} {F p out d : ℕ}
    (hQ : LinearIndependent ℚ Q.col) (pos : 0 < n) (sol : Trial S Q T)
    (pl : Placed H s.pc (code S k s.pc)) (st : Decode.Start F p out d n s (svpBits Q)) :
    ∃ μ, Run H S F p out d Q T k s μ ∧
      (∀ tie, Segment H s (2 + k * (Decode.ticks (svpBits Q).length T + 1))
        (μ.map (selectedExit Q pos tie d)) ∧
        (μ.map (selectedExit Q pos tie d)).map Exit.value = output S Q T k pos tie) ∧
      ∀ rule, (∀ w ∈ μ.support, Safe Q pos (chooseWords Q pos rule d (views w))) ∧
        μ.toOuterMeasure {w | ¬ Shortest Q (chooseWords Q pos rule d (views w))} ≤
          ((1 : ℝ≥0∞) / 3) ^ k := by
  obtain ⟨μ, r⟩ := call pl st sol
  exact ⟨μ, r, r.asSegment pos, fun rule => ⟨fun _ hw => (r.selected_words pos hQ rule hw).1,
    r.error_bound pos hQ sol rule⟩⟩

-- Executable interfaces.
#print axioms select
#print axioms score
#print axioms greedy
#print axioms test
#print axioms checkPlan
#print axioms Query.winner
#print axioms consume
#print axioms chooseWords
#print axioms saveText
#print axioms reloadText
#print axioms code
#print axioms price

-- Unconditional and adaptive guarantees.
#print axioms amplify
#print axioms release
#print axioms Plan.conditional_miss
#print axioms Plan.conditional_nonshortest
#print axioms Plan.bind_le
#print axioms greedy_safe
#print axioms check_uniform
#print axioms comparison_width
#print axioms bind_step
#print axioms bind_after
#print axioms Run.selected_words
#print axioms Run.resume
#print axioms physical_ask
#print axioms physical

end CVPRelease.SVPBoost
