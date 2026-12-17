import ExactCVP.ReleaseFlagBoundStages

/-!
# Partial histories and arbitrary greedy tapes

The bound for an in-flight query uses only the preceding comparisons.
The total replay below also constructs a transcript from a family of
tapes and tie rules, each allowed to inspect the current basis.
-/

namespace CVPRelease.FlagBound

open Spec Spine CVPBase CVPBase.Distance
open FlagStep (Changes run queryAt)
open SVPBoost (Tie Tape greedy)
open Projector (squares)
open LinftySVP.Algorithm (bits)

variable {m n k B : ℕ} {A : Basis m n} {cs : Changes n}

/-- Only pivots strictly before the cut are constrained. -/
def Through (A : Basis m n) (cs : Changes n) (k : ℕ) : Prop :=
  ∀ i : Fin n, i.val < k → ∃ z : Coeff (n - i.val), cs i = Pivot.pivot z ∧ z ≠ 0 ∧
    squared (queryAt A cs i) 0 z ≤ squares (run A cs i.val).basis i

/-- Complete a prefix by choosing the first projected column at every
remaining query. This extension is only used to prove locality. -/
def pad (cs : Changes n) (k : ℕ) : Changes n :=
  fun i => if i.val < k then cs i else Pivot.pivot (SVPBoost.unit (FlagStep.first i))

theorem run_pad (A : Basis m n) (cs : Changes n) {l : ℕ} (hl : l ≤ k) :
    run A (pad cs k) l = run A cs l :=
  FlagStep.run_congr A fun _ hj => ite_eq_left (hj.trans_le hl)

theorem Through.accepted_pad (h : Through A cs k) : Accepted A (pad cs k) := by
  intro i
  by_cases hi : i.val < k
  · rw [queryAt, run_pad A cs hi.le, pad, ite_eq_left hi]
    exact h i hi
  · refine ⟨SVPBoost.unit (FlagStep.first i), ite_eq_right hi, SVPBoost.unit_ne _, ?_⟩
    exact (SVPBoost.projected_first _ i).le

theorem Through.stage (h : Through A cs k) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ r j, Fits B (A r j)) : StageBounds A B k (run A cs k) := by
  rw [← run_pad A cs (le_refl k)]
  exact h.accepted_pad.stage hA ha k

/-- A polynomial input and output bound before the caller supplies the
current pivot. The unused suffix of the transcript may even be singular. -/
theorem next_query (hA : LinearIndependent ℚ A.col) (ha : ∀ r j, Fits B (A r j))
    (i : Fin n) (h : Through A cs i.val) :
    let Q := queryAt A cs i
    (0 < n - i.val ∧ LinearIndependent ℚ Q.col) ∧
    (∀ r j, Fits (scale m n B ^ 6) (Q r j)) ∧ (svpBits Q).length ≤ scale m n B ^ 8 ∧
    ∀ (tie : Tie (n - i.val)) (xs : Tape (n - i.val)),
      let z := greedy (run A cs i.val).basis i tie xs
      z ≠ 0 ∧ squared Q 0 z ≤ squares (run A cs i.val).basis i ∧
        (∀ j, 2 * bits (z j) + 2 ≤ scale m n B ^ 8) ∧ (answer z).length ≤ scale m n B ^ 9 := by
  have q := h.accepted_pad.query hA ha i
  have eq : queryAt A (pad cs i.val) i = queryAt A cs i := by
    rw [queryAt, run_pad A cs le_rfl, queryAt]
  have result := And.intro q.legal (And.intro q.fields (And.intro q.length q.selected))
  rw [eq, run_pad A cs le_rfl] at result
  exact result

/-- Each choice may depend on the whole current matrix. No restriction
on the contents or lengths of these tapes is imposed. -/
abbrev Choices (m n : ℕ) := (i : Fin n) → Basis m n → Tie (n - i.val) × Tape (n - i.val)

/-- One greedy pivot at a given state. -/
def choose (f : Choices m n) (i : Fin n) (M : Basis m n) : Tiny.Change (n - i.val) :=
  let p := f i M
  Pivot.pivot (greedy M i p.1 p.2)

/-- Follow a deterministic path using exactly the same state update as
`FlagStep.run`. The run saturates at rank n. -/
def follow (A : Basis m n) (f : Choices m n) : ℕ → LLLState m n
  | 0 => Tiny.start A
  | l + 1 =>
    let s := follow A f l
    if hl : l < n then FlagStep.accumulate s ⟨l, hl⟩ (choose f ⟨l, hl⟩ s.basis) else s

/-- The concrete suffix change at each query of this path. -/
def transcript (A : Basis m n) (f : Choices m n) : Changes n :=
  fun i => choose f i (follow A f i.val).basis

theorem run_transcript (A : Basis m n) (f : Choices m n) (k : ℕ) :
    run A (transcript A f) k = follow A f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [FlagStep.run, follow, ih]
    rfl

theorem transcript_accepted (hA : LinearIndependent ℚ A.col) (f : Choices m n) :
    Accepted A (transcript A f) := by
  apply accepted_of_greedy hA
  intro i
  rw [run_transcript]
  exact ⟨(f i _).1, (f i _).2, rfl⟩

#print axioms pad
#print axioms choose
#print axioms follow
#print axioms transcript

end CVPRelease.FlagBound
