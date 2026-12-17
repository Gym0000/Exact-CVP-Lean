import ExactCVP.ReleaseSplit
import ExactCVP.ReleaseWire
import CVP.ListBridge
import CVP.Recombination
import Mathlib
import ExactCVP.ReleaseTwiceBounds
import ExactCVP.ReleaseTwiceEdges
import ExactCVP.ReleaseTwiceGroup

/-!
# Integer recombination for the original CVP input

* `inputDen_eq` identifies the one product used in `prepare`. The executable
  rows are `Cleared.W'`, `Cleared.Z'` and `Cleared.V'`.
* `label_iff_exact`, `recombine` and `score_squared` apply to every
  cross-pair in a common digit group. `Tables.block_score` applies even
  to a padded position, and `Tables.query_ac` gives the wire orientation.
* `Tables.optimal_iff_nearest` transports all minima, given one represented
  nearest coefficient. `Tables.guarantee` retains the execution certificates
  from `Split.integer_guarantee`. `triangle_twice` gives the probability
  bound on the decoded coefficient under the closed solver hypothesis.
* `pairs`, `keepRows` and `runPairsWith` give an optional list interface.
  `group_success` accepts a witness directly in the geometric finsets.
* `Tables.row_bits` bounds every magnitude using only source coefficient
  widths and the original wire length.

The callers are reference functions over the imported split experiments.
No RAM cost for constructing or traversing the tables is asserted.
-/

namespace CVPRelease.Twice

open Spec
open scoped ENNReal

/-- Moving the entire target between translates preserves every comparison
key, including for independently chosen midpoint and difference indices. -/
theorem Tables.same_keys {m n u v w T : ℕ} (R : Tables n u v w) (h : Coeff n)
    (B : Basis m n) (t : Fin m → ℚ) (hT : 0 < T) (e : R.Compatible) :
    (R.search h B t t 0 hT).key = (R.search h B t 0 t hT).key := by
  funext p
  exact (R.cost_key h B (Placement.left t) e p).trans
    (R.cost_key h B (Placement.right t) e p).symm

/-- One uniform triangle time bound supplies the two actual interpreted
callers. Each orientation succeeds with probability at least two thirds.
They may return different nearest coefficients. -/
theorem triangle_both {solver : LinftySVP.Algorithm.Program} {δ : ℝ} (hz : Triangle solver δ) :
    ∃ (τ : ℕ → ℕ) (K : ℕ), 0 < K ∧
      (∀ P : ℕ, 2 ≤ P → (τ P : ℝ) ≤ K * (P : ℝ)^((3 : ℝ) - δ)) ∧
      Signed.Calls solver τ ∧
      ∀ {m n u v w T : ℕ} (R : Tables n u v w) (h : Coeff n)
        (B : Basis m n) (t : Fin m → ℚ) (hT : 0 < T),
        R.Compatible → (∃ p, Nearest B t (R.decode h p)) →
        let run := fun t₁ t₂ => R.runWith h B t t₁ t₂ hT (M := PMF)
          (fun P k e => e.eval (Signed.oracle solver τ P k))
        (2 : ℝ≥0∞) / 3 ≤ (run t 0).toOuterMeasure {z | Nearest B t z} ∧
        (2 : ℝ≥0∞) / 3 ≤ (run 0 t).toOuterMeasure {z | Nearest B t z} := by
  obtain ⟨τ, K, pos, rate, calls, all⟩ := triangle_twice hz
  refine ⟨τ, K, pos, rate, calls, ?_⟩
  intro m n u v w T R h B t hT e hit
  simp only [Tables.runWith_law]
  exact ⟨all R h B t t 0 hT (Placement.left t) e hit,
    all R h B t 0 t hT (Placement.right t) e hit⟩

#print axioms inputDen
#print axioms prepare
#print axioms recover
#print axioms Tables.search
#print axioms Tables.decode
#print axioms Tables.runWith
#print axioms runPairsWith
#print axioms Tables.same_keys
#print axioms Tables.optimal_iff_nearest
#print axioms Tables.guarantee
#print axioms triangle_twice
#print axioms triangle_both
#print axioms group_success
#print axioms Tables.row_bits

end CVPRelease.Twice
