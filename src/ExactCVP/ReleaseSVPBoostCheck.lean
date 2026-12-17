import ExactCVP.ReleaseSVPBoostProjected

/-!
# A finite check of the projected columns

The plan visits proper cuts in column order and stops on the first
violation. Rejection exhibits an inequality against a nonzero lattice
point, even when the solver missed. On histories with optimal winners
the test is equivalent to the public rational reduction predicate.
-/

namespace CVPRelease.SVPBoost

open Spec (Basis Coeff)
open LinftySVP.Algorithm (Program)
open CVP.Parameters (Cost HasRate)
open scoped ENNReal

variable {m n : ℕ} (A : Basis m n)

/-- History-dependent policy for the fixed sequence of projected queries. -/
abbrev Rules (n : ℕ) := List Record → (i : Fin n) → Tape (n-i.val) → Tie (n-i.val)

/-- The arithmetic step of the checker, applied to the actual replies. -/
def test (i : Fin n) (tie : Tie (n-i.val)) (xs : Tape (n-i.val)) : Bool :=
  checkColumn A i (greedy A i tie xs)

theorem test_accepts (i : Fin n) (tie : Tie (n-i.val)) (xs : Tape (n-i.val))
    (ok : ColumnBound A i) : test A i tie xs = true :=
  (checkColumn_eq A i _).mpr (ok _ (select_spec _ _ _ _).ne)

theorem test_iff (i : Fin n) (tie : Tie (n-i.val)) (xs : Tape (n-i.val))
    (h : Hit (Projector.image A i.val) xs) : test A i tie xs = true ↔ ColumnBound A i := by
  obtain ⟨_, mem, best⟩ := h
  exact checkColumn_iff A i (select_hit _ _ _ mem best)

def RankedCuts : Prop := ∀ i : Fin n, Ranked (Projector.image A i.val)

theorem rankedCuts (hA : LinearIndependent ℚ A.col) : RankedCuts A :=
  fun i => (ranked_iff _).mpr (Projector.image_independent A hA i.val)

variable (cert : RankedCuts A) (rules : Rules n)

/-- A mathematical plan of fresh queries with an explicit stopping rule.
Only certified full-rank nodes are formed. -/
def checks : (is : List (Fin n)) → List Record → Plan Bool is.length
  | [], _ => .done true
  | i :: is, rs =>
    let q := projected A i (rules rs i)
    Plan.ask q (cert i) fun xs z =>
      if checkColumn A i z then checks is (rs ++ [⟨q, xs⟩]) else .done false

def checkPlan : Plan Bool (List.finRange n).length :=
  checks A cert rules (List.finRange n) []

variable {S : Program} {τ : Cost} {k : ℕ}

theorem checks_spec (is : List (Fin n)) (rs : List Record) {v : Log Bool}
    (hv : v ∈ ((checks A cert rules is rs).run S τ k).support) :
    ((∀ i ∈ is, ColumnBound A i) → v.2 = true) ∧
    (All Record.optimal v → v.2 = true → ∀ i ∈ is, ColumnBound A i) := by
  induction is generalizing rs v with
  | nil =>
    rw [checks, Plan.run, PMF.mem_support_pure_iff] at hv
    subst v
    simp
  | cons i is ih =>
    rw [checks] at hv
    obtain ⟨xs, _, w, hw, rfl⟩ := (Plan.support_ask _ _ _ v).mp hv
    let q := projected A i (rules rs i)
    change w ∈ (Plan.run S τ k (if checkColumn A i (q.winner xs) then
      checks A cert rules is (rs ++ [⟨q, xs⟩]) else .done false)).support at hw
    split at hw
    · next ok =>
      obtain ⟨accept, sound⟩ := ih _ hw
      constructor
      · intro h
        exact accept (List.forall_mem_cons.mp h).2
      · intro all yes
        have parts : Record.optimal ⟨q, xs⟩ ∧ All Record.optimal w := List.forall_mem_cons.mp all
        exact List.forall_mem_cons.mpr
          ⟨(checkColumn_iff A i parts.1).mp ok, sound parts.2 yes⟩
    · next no =>
      rw [Plan.run, PMF.mem_support_pure_iff] at hw
      subst w
      constructor
      · intro h
        exact (no (test_accepts A i (rules rs i xs) xs (List.forall_mem_cons.mp h).1)).elim
      · intro _ nope
        contradiction

theorem check_spec {v : Log Bool} (hv : v ∈ ((checkPlan A cert rules).run S τ k).support) :
    (Projector.Reduced A → v.2 = true) ∧
    (All Record.optimal v → (v.2 = true ↔ Projector.Reduced A)) := by
  obtain ⟨yes, no⟩ := checks_spec A cert rules (List.finRange n) [] hv
  have accept : Projector.Reduced A → v.2 = true := fun h => yes fun i _ => h i
  exact ⟨accept, fun all => ⟨fun ok i => no all ok i (List.mem_finRange i), accept⟩⟩

/-- False rejection is impossible, and a false acceptance costs at most
the adaptive union bound. The number of calls can be smaller than n. -/
theorem check_error (h : (checkPlan A cert rules).Honest S τ k) :
    ((checkPlan A cert rules).run S τ k).toOuterMeasure
      {v | ¬ (v.2 = true ↔ Projector.Reduced A)} ≤ (n : ℝ≥0∞) * error k := by
  have bound := (checkPlan A cert rules).nonshortest_le h
  conv at bound => rhs; rw [List.length_finRange]
  refine le_trans (((checkPlan A cert rules).run S τ k).toOuterMeasure_mono ?_) bound
  rintro v ⟨bad, hv⟩ all
  exact bad ((check_spec A cert rules hv).2 all)

theorem check_uniform {ρ : ℝ} (solver : Spec.ExactSVP S ρ) :
    ∃ τ : Cost, HasRate τ ρ ∧ ∀ (m n : ℕ) (A : Basis m n) (hA : LinearIndependent ℚ A.col)
      (rules : Rules n) (k : ℕ),
      ((checkPlan A (rankedCuts A hA) rules).run S τ k).toOuterMeasure
        {v | ¬ (v.2 = true ↔ ShortRank.TwoHKZ (CVP.ListCard.groupOf A)
          (RationalChart.columnMap A))} ≤ (n : ℝ≥0∞) * error k := by
  obtain ⟨τ, rate, sol⟩ := uniform solver
  refine ⟨τ, rate, ?_⟩
  intro m n A hA rules k
  rw [← Projector.reduced_iff_twoHKZ A hA]
  exact check_error A (rankedCuts A hA) rules (Plan.honest_of_uniform sol k _)

#print axioms checks
#print axioms checkPlan
#print axioms test
#print axioms test_accepts
#print axioms rankedCuts
#print axioms test_iff
#print axioms checks_spec
#print axioms check_spec
#print axioms check_error
#print axioms check_uniform

end CVPRelease.SVPBoost
