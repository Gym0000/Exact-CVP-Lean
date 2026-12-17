import ExactCVP.ReleaseGreedyHistory
import ExactCVP.ReleaseRectExecution

/-!
# The adaptive error bound for the greedy reduction

The same public solver and uniform rate witness are used at every rank.
Only the trials in one fresh batch form a product. Across successive
bases the argument uses conditional bounds and a union bound.
-/

namespace CVPRelease.Greedy

open LinftySVP.Algorithm (Program)
open Spec (Basis svpBits)
open SVPBoost (Hit)
open scoped ENNReal

variable {m n : ℕ} {S : Program} {ρ : ℝ}
  (A : Basis m n) (k : ℕ) (hs : Spec.ExactSVP S ρ) (hA : LinearIndependent ℚ A.col)

include hA

/-- Specialize the public trial contract at the current projection. The
argument is valid even when the preceding lists contain no good replies. -/
theorem query_trial (x : Tapes n) (i : Fin n) :
    let Q := query A x i
    SVPBoost.Trial S Q (Rect.cost hs (n-i.val) (svpBits Q).length) := by
  obtain ⟨pos, full⟩ := query_legal A x i hA
  exact Rect.query_trial _ hs pos full

/-- Each supported batch is the decoded image of actual standalone trials
with the charged time and peak space, even for malformed return buffers. -/
theorem batch_executions {x : Tapes n}
    (hx : x ∈ (history A k S (Rect.cost hs) n).support) (i : Fin n) :
    let Q := query A x i
    let t := Rect.cost hs (n-i.val) (svpBits Q).length
    ∃ ss ∈ (SVPBoost.paths S Q t k).support,
      SVPBoost.Costs S Q t k ss ∧ ss.map (SVPBoost.decoded Q) = x i := by
  intro Q t
  have h : x i ∈ (SVPBoost.tapes S Q t k).support :=
    history_supported A x k S (Rect.cost hs) le_rfl hx i i.isLt
  rw [← SVPBoost.paths_map, PMF.mem_support_map_iff] at h
  obtain ⟨ss, hss, e⟩ := h
  exact ⟨ss, hss, SVPBoost.path_costs (query_trial A hs hA x i) hss, e⟩

theorem query_miss (x : Tapes n) (i : Fin n) :
    (batch S (Rect.cost hs) k (query A x i)).toOuterMeasure
      {ys | ¬ Hit (query A x i) ys} ≤ SVPBoost.error k := by
  obtain ⟨pos, full⟩ := query_legal A x i hA
  exact SVPBoost.miss_le pos full (query_trial A hs hA x i) k

/-- The probability of the first miss in any prefix, including the empty one. -/
theorem history_error {j : ℕ} (hj : j ≤ n) :
    (history A k S (Rect.cost hs) j).toOuterMeasure {x | ¬ Hits A x j} ≤
      (j : ℝ≥0∞) * SVPBoost.error k := by
  induction j with
  | zero => simp [history, Hits]
  | succ j ih =>
    let i : Fin n := ⟨j, hj⟩
    rw [history_succ A i k S (Rect.cost hs), Nat.cast_succ, add_mul, one_mul]
    refine (SVPBoost.bind_failure_le _ _ {x | ¬ Hits A x j} _ ?_).trans
      (add_le_add (ih (Nat.le_of_lt hj)) le_rfl)
    intro x _ good
    have old : Hits A x i.val := not_not.mp good
    rw [PMF.toOuterMeasure_map_apply]
    refine le_trans ((batch S (Rect.cost hs) k (query A x i)).toOuterMeasure.mono ?_)
      (query_miss A k hs hA x i)
    intro ys bad hit
    exact bad (record_all A x i ys (fun _ Q vs => Hit Q vs) old hit)

theorem history_success :
    1 - (n : ℝ≥0∞) * ((1 : ℝ≥0∞) / 3)^k ≤
      (history A k S (Rect.cost hs) n).toOuterMeasure {x | Hits A x n} :=
  SVPBoost.success_of_error _ _ (history_error A k hs hA le_rfl)

/-- All deterministic guarantees and the exact projected minima hold
together with at least the stated probability on the returned state. -/
theorem law_success :
    1 - (n : ℝ≥0∞) * ((1 : ℝ≥0∞) / 3)^k ≤
      (law A k S (Rect.cost hs)).toOuterMeasure
        {s | Output A s ∧ Optimal s.basis ∧ Projector.Ready s.basis n} := by
  rw [law_eq_map, PMF.toOuterMeasure_map_apply]
  refine (history_success A k hs hA).trans
    ((history A k S (Rect.cost hs) n).toOuterMeasure.mono ?_)
  intro x good
  exact ⟨replay_output A x hA, optimal_of_hits A x good, ready_of_hits A x hA good⟩

/-- Success mass for the projector interface alone, for every rank and count. -/
theorem ready_probability :
    1 - (n : ℝ≥0∞) * ((1 : ℝ≥0∞) / 3)^k ≤
      (law A k S (Rect.cost hs)).toOuterMeasure {s | Projector.Ready s.basis n} :=
  (law_success A k hs hA).trans
    ((law A k S (Rect.cost hs)).toOuterMeasure.mono (fun _ h => h.2.2))

#print axioms query_trial
#print axioms batch_executions
#print axioms query_miss
#print axioms history_error
#print axioms history_success
#print axioms law_success
#print axioms ready_probability

end CVPRelease.Greedy
