import ExactCVP.ReleaseProjector
import ExactCVP.ReleaseTiny
import ReleaseSpec
import ExactCVP.ReleaseFlagStepBoundary

/-!
# Constructing the reduction certificate from rectangular SVP replies

* `query_legal` and `query_trials` apply to the exact image at each cut.
* `update` applies the supplied suffix matrix. `push_block_concat` gives
  the corresponding conversion of integer coefficients.
* `step` also size-reduces and returns the composed coefficient map.
  `step_unconditional` applies without a reply or determinant condition.
  `step_spec` adds the successful pivot and partial reduction guarantees.
* `run_spec` consumes a transcript of successful calls. `run_minimal`
  gives the exact inequality at every final cut. `run_projector` feeds
  the resulting basis to the existing rational projection schedule.

All success hypotheses refer to the query on the current basis. Neither
the completion routine nor a solver is chosen in this module.
-/

namespace CVPRelease.FlagStep

open Spec CVPBase CVPBase.Distance
open Projector (image squares)

variable {m n k l : ℕ} {A : Basis m n} {cs : Changes n}

/-- Once the cut is reached, the prefix lattice is fixed for the rest
of the run. Later completions can be arbitrary integer matrices. -/
theorem run_prefix_stable (A : Basis m n) (cs : Changes n) (hkl : k ≤ l) :
    prefixLattice (run A cs l).basis k = prefixLattice (run A cs k).basis k := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hkl ih =>
    by_cases hl : l < n
    · let j : Fin n := ⟨l, hl⟩
      rw [run_basis A cs j, step_basis, prefixLattice_sizeReduce,
        update_prefixLattice _ j _ hkl]
      exact ih
    · rw [run, dite_eq_right hl]
      exact ih

/-- The actual queried quotient persists in the final basis. No assumption
on the length of any reply is needed for this identity. -/
theorem run_image_lattice (A : Basis m n) (hc : ∀ j : Fin n, |(cs j).det| = 1)
    (i : Fin n) :
    columnLattice (image (run A cs n).basis i.val) = columnLattice (queryAt A cs i) := by
  have same (k : ℕ) : columnLattice (run A cs k).basis = columnLattice A := by
    rw [run_coordinates]
    exact columnLattice_mul_unimodular _ (run_unimodular A cs fun j _ => hc j)
  exact image_lattice_eq ((same n).trans (same i.val).symm)
    (run_prefix_stable A cs i.isLt.le)

/-- The stronger, factor-one inequalities hold simultaneously in the final
coordinates. Each minimum is the score of the corresponding actual reply. -/
theorem run_minimal (hs : SuccessfulThrough A cs n) (i : Fin n) :
    let B := (run A cs n).basis
    (∃ v : Coeff (n - i.val), Shortest (queryAt A cs i) v ∧
      squares B i = squared (queryAt A cs i) 0 v) ∧
    ∀ y : Coeff (n - i.val), y ≠ 0 → squares B i ≤ squared (image B i.val) 0 y := by
  intro B
  obtain ⟨v, hv, g, hg, he⟩ := (hs i i.isLt).reply
  have score : squares B i = squared (queryAt A cs i) 0 v :=
    (run_squares A cs i).trans (shortest_of_multiple hv hg he).2
  refine ⟨⟨v, hv, score⟩, ?_⟩
  intro y hy
  have same := run_image_lattice A (cs := cs) (fun j => (hs j j.isLt).unimodular) i
  obtain ⟨w, hw, hwv⟩ := nonzero_representative same hy
  rw [score, ← squared_eq_of_point_eq hwv]
  exact hv.2 w hw

/-- The supplied rational schedule is now certified directly from the
input and successful transcript, with its own positive budget and variance.
The coefficient map transports answers at the original target. -/
theorem run_projector (hA : LinearIndependent ℚ A.col) (hs : SuccessfulThrough A cs n)
    (x : Fin m → ℚ) (sSq : ℚ) (budget : ℕ)
    (hb : n ≤ budget) (hpos : 0 < budget) (hv : 0 < sSq) :
    let s := run A cs n
    let D : Projector.Problem m := ⟨n, s.basis, x⟩
    let ks := Projector.schedule s.basis sSq budget
    s.Represents A ∧ Projector.Chain budget D sSq ks ∧
      ks.length ≤ n + 1 ∧ ks.sum = n ∧ (∀ k ∈ ks.tail, 0 < k) ∧
      ks.foldl Projector.Problem.cut D = D.cut n ∧
      (∀ z : Coeff n, Nearest A x (Tiny.push s.change z) ↔ Nearest s.basis x z) := by
  intro s D ks
  obtain ⟨_, hr, _, _, ready, transport⟩ := run_spec hA hs
  have input : Projector.Ready D.basis budget := ⟨hr.independent, ready.reduced, hb⟩
  obtain ⟨chain, len, total, pos, last⟩ := Projector.schedule_spec D sSq input hpos hv
  exact ⟨hr, chain, len, total, pos, last, transport x⟩

-- Executable operations, including the normalization index and transcript replay.
#print axioms first
#print axioms suffix
#print axioms block
#print axioms update
#print axioms step
#print axioms accumulate
#print axioms run
#print axioms queryAt
#print axioms Tiny.push
#print axioms Projector.image

-- Invariant, query interface, and invariance on dependent data.
#print axioms Partial
#print axioms partial_zero
#print axioms Partial.mono
#print axioms partial_full_iff
#print axioms Partial.succ
#print axioms query_legal
#print axioms query_trials
#print axioms nonzero_representative
#print axioms squared_eq_of_point_eq
#print axioms image_lattice_eq
#print axioms Partial.transfer
#print axioms gs_sizeReduce
#print axioms squares_sizeReduce
#print axioms image_lattice_sizeReduce
#print axioms partial_sizeReduce_iff
#print axioms reduced_sizeReduce_iff

-- The block matrix and the raw update.
#print axioms offset_first
#print axioms block_prefix
#print axioms block_suffix
#print axioms block_split
#print axioms block_det
#print axioms block_unimodular
#print axioms push_block_concat
#print axioms update_coordinates
#print axioms update_point
#print axioms update_prefix
#print axioms update_suffix_col
#print axioms lift_eq_suffix_point
#print axioms update_suffix
#print axioms update_prefixLattice
#print axioms update_projectOff
#print axioms update_gs_before
#print axioms update_squares_before
#print axioms update_image
#print axioms update_gs
#print axioms update_lattice
#print axioms update_independent
#print axioms Partial.update

-- The reply and the descending pass.
#print axioms score_eq_dot
#print axioms score_nonneg
#print axioms score_pos
#print axioms score_smul
#print axioms shortest_of_multiple
#print axioms shortest_multiplier_eq_one
#print axioms update_score
#print axioms update_gs_reply
#print axioms update_score_reply
#print axioms pivot_minimal
#print axioms Partial.advance
#print axioms Success
#print axioms Success.of_nat
#print axioms Success.advance
#print axioms step_basis
#print axioms step_change
#print axioms pass_det
#print axioms step_det
#print axioms step_coordinates
#print axioms step_point
#print axioms step_score
#print axioms step_lattice_le
#print axioms step_sizeReduced
#print axioms step_gs
#print axioms step_squares
#print axioms step_partial_iff
#print axioms step_unconditional
#print axioms step_represents
#print axioms step_lattice
#print axioms step_nearest_iff
#print axioms Partial.step_of_unimodular
#print axioms Success.step_advance
#print axioms Success.step_minimal
#print axioms step_spec

-- A sequence of calls, boundary cases, and the final projector.
#print axioms Changes
#print axioms SuccessfulThrough
#print axioms run_zero
#print axioms run_succ
#print axioms run_basis
#print axioms run_change
#print axioms run_coordinates
#print axioms run_unimodular
#print axioms run_represents
#print axioms queryAt_legal
#print axioms run_partial
#print axioms run_gs_stable
#print axioms run_gs
#print axioms run_squares
#print axioms run_sizeReduced
#print axioms run_reduced
#print axioms run_spec
#print axioms run_congr
#print axioms queryAt_congr
#print axioms run_saturated
#print axioms run_empty
#print axioms queryAt_zero
#print axioms queryAt_last
#print axioms last_step
#print axioms update_one
#print axioms step_zero_change
#print axioms step_zero_not_partial
#print axioms run_prefix_stable
#print axioms run_image_lattice
#print axioms run_minimal
#print axioms run_projector

end CVPRelease.FlagStep
