import ExactCVP.ReleaseSVPBoostAdaptive

/-!
# Freshness at an adaptive visit

The event deciding which histories to count can inspect the entire earlier
log and the current query. The inequality is multiplied by the probability
of reaching such a history, so it also applies to null events and early stops.
-/

namespace CVPRelease.SVPBoost

open LinftySVP.Algorithm (Program)
open CVP.Parameters (Cost)
open scoped ENNReal

variable {α β : Type} {S : Program} {τ : Cost} {k u : ℕ}

/-- Zero-based visit, including the current record but excluding it from
the earlier history. A stopped execution does not visit missing indices. -/
def visit (i : ℕ) (P : List Record → Record → Prop) : Set (Log α) :=
  {v | ∃ r, v.1[i]? = some r ∧ P (v.1.take i) r}

theorem visit_succ (i : ℕ) (P : List Record → Record → Prop) (r : Record) :
    (prepend (α := α) r) ⁻¹' visit (i+1) P =
      visit i (fun rs a => P (r :: rs) a) := by
  ext v
  simp [visit, prepend]

theorem visit_head (q : Query) (full : Ranked q.matrix)
    (next : Tape q.rank → Spec.Coeff q.rank → Plan α u) (P : List Record → Record → Prop) :
    ((Plan.ask q full next).run S τ k).toOuterMeasure (visit 0 P) =
      (q.law S τ k).toOuterMeasure {xs | P [] ⟨q, xs⟩} := by
  classical
  rw [Plan.run_ask, PMF.toOuterMeasure_bind_apply]
  conv => rhs; rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun xs => ?_
  rw [PMF.toOuterMeasure_map_apply]
  by_cases h : P [] ⟨q, xs⟩
  · have he : (prepend (α := α) ⟨q, xs⟩) ⁻¹' visit 0 P = Set.univ := by
      ext v
      simp [visit, prepend, h]
    rw [he, (PMF.toOuterMeasure_apply_eq_one_iff ..).mpr (Set.subset_univ _), mul_one,
      Set.indicator_of_mem h]
  · have he : (prepend (α := α) ⟨q, xs⟩) ⁻¹' visit 0 P = ∅ := by
      ext v
      simp [visit, prepend, h]
    rw [he, Set.indicator_of_notMem h]
    simp

private theorem bind_relative (p : PMF α) (K : α → PMF β) (A B : Set β) (e : ℝ≥0∞)
    (h : ∀ a ∈ p.support, (K a).toOuterMeasure A ≤ (K a).toOuterMeasure B * e) :
    (p.bind K).toOuterMeasure A ≤ (p.bind K).toOuterMeasure B * e := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_mul_right]
  apply tsum_le_tsum
  intro a
  change p a * (K a).toOuterMeasure A ≤ p a * (K a).toOuterMeasure B * e
  rw [mul_assoc]
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_right (h a ha) _
  · simp [(p.apply_eq_zero_iff a).mpr ha]

/-- Lift any relative comparison of two fresh-batch events to the same
comparison at visit i. The customer may inspect all preceding replies. -/
theorem Plan.visit_le (p : Plan α u) (h : p.Honest S τ k) (i : ℕ)
    (P R : List Record → Record → Prop) (e : ℝ≥0∞)
    (localBound : ∀ rs (q : Query), LinearIndependent ℚ q.matrix.col → q.Honest S τ →
      (q.law S τ k).toOuterMeasure {xs | P rs ⟨q, xs⟩} ≤
        (q.law S τ k).toOuterMeasure {xs | R rs ⟨q, xs⟩} * e) :
    (p.run S τ k).toOuterMeasure (visit i P) ≤ (p.run S τ k).toOuterMeasure (visit i R) * e := by
  induction p generalizing i P R with
  | done a => simp [Plan.run, visit]
  | ask q rank next ih =>
    obtain ⟨sol, children⟩ := h
    cases i with
    | zero =>
      rw [visit_head, visit_head]
      exact localBound [] q rank.full sol
    | succ i =>
      rw [Plan.run_ask]
      apply bind_relative
      intro xs hx
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply, visit_succ, visit_succ]
      exact ih xs _ (children xs hx) i _ _ (fun rs => localBound (⟨q, xs⟩ :: rs))

/-- On any history event, including histories with earlier misses, the
conditional probability of no shortest reply is at most one third to the k. -/
theorem Plan.conditional_miss (p : Plan α u) (h : p.Honest S τ k) (i : ℕ)
    (E : List Record → Query → Prop) :
    (p.run S τ k).toOuterMeasure (visit i fun rs r => E rs r.q ∧ ¬ r.hit) ≤
      (p.run S τ k).toOuterMeasure (visit i fun rs r => E rs r.q) * ((1 : ℝ≥0∞) / 3) ^ k := by
  refine p.visit_le h i _ _ _ ?_
  intro rs q full sol
  by_cases he : E rs q
  · simp only [he, true_and, Set.ofPred_true]
    rw [(PMF.toOuterMeasure_apply_eq_one_iff ..).mpr (Set.subset_univ _), one_mul]
    exact miss_le q.pos full sol k
  · simp [he]

theorem Plan.conditional_nonshortest (p : Plan α u) (h : p.Honest S τ k) (i : ℕ)
    (E : List Record → Query → Prop) :
    (p.run S τ k).toOuterMeasure (visit i fun rs r => E rs r.q ∧ ¬ r.optimal) ≤
      (p.run S τ k).toOuterMeasure (visit i fun rs r => E rs r.q) * error k := by
  refine le_trans ((p.run S τ k).toOuterMeasure.mono ?_) (p.conditional_miss h i E)
  rintro v ⟨r, hr, he, bad⟩
  exact ⟨r, hr, he, mt Record.hit_optimal bad⟩

#print axioms visit_succ
#print axioms bind_relative
#print axioms visit_head
#print axioms Plan.visit_le
#print axioms Plan.conditional_miss
#print axioms Plan.conditional_nonshortest

end CVPRelease.SVPBoost
