import ExactCVP.ReleaseRationalChart
import ExactCVP.ReleaseNext
import ExactCVP.ReleaseProjectorSchedule

/-!
# Exact rational projection for recursive CVP calls

* `image`, `squares` and `RationalChart.projectOff` compute the new columns,
  squared lengths and target in the original row coordinates.
* `columnMap_image`, `image_independent`, `squares_image` and `groupOf_image`
  identify these data with the projected suffix. `suffixCoordinate_v` and
  `image_coords` identify the two directions of the actual integer chart.
* `Reduced` is the rational, integer-quantified form of the factor-two HKZ
  hypothesis on the given matrix. `reduced_iff_twoHKZ` and `image_reduced`
  explain why no further reduction hypothesis is needed.
* `Problem.cut_cut` collapses consecutive cuts, including empty and full
  cuts. `squared_image_image` gives pointwise equality of rational scores.
* `step_spec`, `StepSpec.recurse` and `recursive_spec` certify the supplied
  search and its iteration. `Chain.at_prefix` recovers a certified call
  after any proper prefix of the computed schedule.
-/

namespace CVPRelease.Projector

open CVP.FixedMoves (Ambient)
open CVP.FlagBasis CVP.RankGap CVP.Parameters CVP.GaussianMass
open CVP.ListCard (groupOf)
open CVP.ParityMass.Discrete (rank)
open CVPBase RationalChart ShortRank
open scoped InnerProductSpace

variable {p m n : ℕ} {sSq : ℚ} {D : Problem p} {ks : List ℕ}

/-- The selected rank and mass bounds on the actual matrix image. This
version includes budget zero, when the input necessarily has no columns. -/
theorem chosen_projection (A : Spec.Basis p m) (sSq : ℚ) (h : Ready A n) (hs : 0 < sSq) :
    let z := step A sSq n
    let t := z.cut.val
    let P := groupOf (image A t)
    let s := Real.sqrt sSq
    let w := Pick.w s n z.index
    t = Pick.k (columnMap A) (Pick.r s n z.index) ∧ DiscreteTopology P ∧
      rank P = m - t ∧ FiniteMass (P : Set (Ambient p)) w ∧
      mass (P : Set (Ambient p)) w ≤ (2 : ℝ) ^ (2 + 7 * ell n * (n / ell n ^ 3)) ∧
      ∀ d : ℕ, 16 * (d : ℝ) ≤ logRatio (groupOf A) s →
        16 * d ≤ Pick.k (columnMap A) ((n : ℝ) * s) ∧ 16 * d ≤ t ∧ rank P + 16 * d ≤ m := by
  intro z t P s w
  unfold P
  rw [groupOf_image]
  exact Next.chosen_projection _ _ _ _ (columnMap_injective A h.independent)
    (groupOf_lattice A) h.twoHKZ h.budget hs (cast_squares A)

theorem Chain.current (h : Chain n D sSq ks) :
    StepSpec D.basis D.target sSq n (step D.basis sSq n) := by
  cases h with
  | stop H _ => exact H
  | more H _ _ => exact H

theorem Chain.uncons {k : ℕ} (h : Chain n D sSq (k :: ks)) (hne : ks ≠ []) :
    ∃ v : ℚ, 0 < v ∧ Chain n (D.cut k) v ks := by
  cases h with
  | stop => exact (hne rfl).elim
  | more H hv rest => exact ⟨_, (H.recurse hv).1, rest⟩

/-- At a proper prefix of the run, collapsing all preceding cuts recovers
the precise input to a certified call on the remaining schedule. -/
theorem Chain.at_prefix {us vs : List ℕ} (h : Chain n D sSq (us ++ vs))
    (hs : 0 < sSq) (hne : vs ≠ []) :
    ∃ v : ℚ, 0 < v ∧ Chain n (D.cut us.sum) v vs := by
  induction us generalizing D sSq with
  | nil =>
    rw [List.sum_nil, Problem.cut_zero]
    exact ⟨sSq, hs, h⟩
  | cons k us ih =>
    obtain ⟨v, hv, ht⟩ := h.uncons (by simp [hne])
    rw [List.sum_cons, ← Problem.cut_cut]
    exact ih ht hv

/-- End-to-end specification of a rational input. The initial search uses
the computed squared lengths. Every later search uses their cached suffix.
The terminal matrix has trivial lattice and the terminal target is exactly
the projection off the original column span. -/
theorem recursive_spec (A : Spec.Basis p m) (x : Fin p → ℚ) (sSq : ℚ)
    (hA : LinearIndependent ℚ A.col) (hred : Reduced A)
    (hm : m ≤ n) (hn : 0 < n) (hs : 0 < sSq) :
    let D : Problem p := ⟨m, A, x⟩
    let ks := schedule A sSq n
    let F := ks.foldl Problem.cut D
    StepSpec A x sSq n (Next.step (squares A) sSq n) ∧
      Chain n D sSq ks ∧ ks.length ≤ m + 1 ∧ ks.sum = m ∧ (∀ k ∈ ks.tail, 0 < k) ∧
      F = D.cut m ∧ F.cols = 0 ∧ groupOf F.basis = ⊥ ∧ F.target = projectOff A m x ∧
      euclideanEmbedding F.target =
        (flag (columnMap A) m)ᗮ.starProjection (euclideanEmbedding x) := by
  intro D ks F
  have h : Ready A n := ⟨hA, hred, hm⟩
  obtain ⟨hc, hlen, hsum, hpos, he⟩ := schedule_spec D sSq h hn hs
  have hf : F = D.cut m := he
  refine ⟨hc.current, hc, hlen, hsum, hpos, hf, ?_⟩
  rw [hf]
  exact ⟨Nat.sub_self m, groupOf_image_full A, rfl, embed_target A m x⟩

-- Executable dependencies and public programs.
#print axioms Spec.Basis
#print axioms Exact.gs
#print axioms Exact.dot
#print axioms Exact.point
#print axioms Pick.offset
#print axioms Pick.suffixData
#print axioms projectOff
#print axioms squares
#print axioms image
#print axioms Problem.cut
#print axioms Next.step
#print axioms step
#print axioms scheduleAux
#print axioms schedule

-- Public geometric and recursive guarantees.
#print axioms columnMap_image
#print axioms image_independent
#print axioms cast_squares
#print axioms squares_image
#print axioms embed_target
#print axioms groupOf_image
#print axioms suffixCoordinate_v
#print axioms image_coords
#print axioms image_directions
#print axioms image_twoHKZ
#print axioms reduced_iff_twoHKZ
#print axioms Problem.cut_cut
#print axioms projectOff_image
#print axioms columnLattice_image_image
#print axioms squared_image_image
#print axioms step_spec
#print axioms StepSpec.recurse
#print axioms chosen_projection
#print axioms Chain.current
#print axioms Chain.uncons
#print axioms Chain.at_prefix
#print axioms recursive_spec

end CVPRelease.Projector
