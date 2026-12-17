import ExactCVP.ReleaseAdjCheckPlaced

/-!
# The branch taken by the mixed-radix caller

Both equations use the bit actually returned in memory. On rejection
even the candidate list of the checked request is empty.
-/

namespace CVPRelease.AdjCheck

open Spec (Basis)
open GramCore (Data Column)
open GramRebase (Represents cache)
open LevelReuse (Cache)
open LinftySVP.Algorithm (Memory State Program)
open LinftySVP.Algorithm.Structured

variable {m n a : ℕ} {X : Data m n} {y : Column m} {D : ℤ}
  {A : Basis m n} {t : Fin m → ℚ} {C : Cache n} {u : Memory}
  {P : Program} {z : State}

open Tiny (Request Change)
open MixedRadix (evaluate solve)
open CVPBase (LLLState)

structure Decision (q : Request m n) (u : Memory) : Prop where
  branch : evaluate q = if u 220 = 1 then
    some (MixedRadix.run q.basis q.target (Tiny.table q.basis) q.change) else none
  agrees : evaluate q = q.eval
  accept : u 220 = 1 ↔ q.eval = some (solve q.basis q.target q.change)
  reject : u 220 = 0 ↔ q.eval = none
  noSearch : u 220 = 0 → q.search = none ∧ q.candidates = []

/-- The result holds for every coordinate map. Transport of optimality
uses the additional change-of-basis facts in the greedy corollary. -/
theorem Output.decision (h : Output a C A u) (t : Fin m → ℚ) (U : Change n) :
    Decision (Request.mk A t U) u := by
  let q := Request.mk A t U
  have eq : evaluate q = if u 220 = 1 then some (solve A t U) else none := by
    rw [evaluate, h.flag]
    change (if Tiny.checked (Tiny.table A) then some (solve A t U) else none) = _
    cases Tiny.checked (Tiny.table A) <;> rfl
  have same := MixedRadix.evaluate_eq q
  have binary : u 220 = 0 ∨ u 220 = 1 := by
    rw [h.flag]
    cases Tiny.checked (Tiny.table A) <;> decide
  change Decision q u
  refine ⟨?_, same, ?_, ?_, ?_⟩
  · rw [MixedRadix.run_eq]
    exact eq
  · rw [← same, eq]
    change _ ↔ _ = some (solve A t U)
    split <;> simp_all only [reduceCtorEq, iff_self]
  · rw [← same, eq]
    rcases binary with zero|one
    · simp [zero]
    · simp [one]
  · intro zero
    have fail : Tiny.checked (Tiny.table A) ≠ true := by
      intro ok
      rw [h.flag,ok] at zero
      contradiction
    have no : q.search = none := by
      rw [Request.search]
      exact ite_eq_right fail
    exact ⟨no, by rw [Request.candidates,no]⟩

/-- What a preliminary tape can and cannot cause. The two cases concern
the basis physically represented by this cache, at this cut. -/
structure Outcome (B : Basis m n) (t : Fin m → ℚ) (r : LLLState m n) (u : Memory) : Prop where
  decision : Decision (Request.mk r.basis t r.change) u
  accepted : u 220 = 1 → MixedRadix.Solution B r.basis t r.change
  rejected : u 220 = 0 → LastFailure r.basis u ∧
    evaluate (Request.mk r.basis t r.change) = none
  exact : ∀ x, (Request.mk r.basis t r.change).eval = some x → Spec.Nearest B t x

theorem Output.outcome {B : Basis m n} {r : LLLState m n} (h : Output a C r.basis u)
    (t : Fin m → ℚ) (full : LinearIndependent ℚ B.col) (stage : r.Represents B) :
    Outcome B t r u := by
  have d := h.decision t r.change
  have good : u 220 = 1 → MixedRadix.Solution B r.basis t r.change := fun ok =>
    MixedRadix.transported t stage.independent (h.accept.mp ok) stage.coordinates
      (stage.unimodular full)
  refine ⟨d,good,fun bad => ⟨h.failure bad,d.agrees.trans (d.reject.mp bad)⟩,?_⟩
  intro x hx
  have yes : u 220 = 1 := by
    by_contra no
    have fail := h.reject.mpr (mt h.accept.mpr no)
    rw [d.reject.mp fail] at hx
    contradiction
  have sol := good yes
  rw [sol.accepted] at hx
  exact Option.some.inj hx ▸ sol.nearest

/-- No successful-through or shortestness hypothesis is required. Every
tape, at every cut, gives a full rank change of the original presentation.
The current integer matrix is obtained at the original scale. -/
theorem greedy (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (x : Greedy.Tapes n) (cut : ℕ) (high : 257 ≤ a)
    (h : Input a (cache D (GramRebase.multiply X (Greedy.replay A x cut).change) y) z.mem)
    (live : z.halted = false) (here : At P z.pc (program z.pc)) :
    let r := Greedy.replay A x cut
    let F := cache D (GramRebase.multiply X r.change) y
    ∃ v, Execution a F r.basis P z v ∧ Outcome A t r v.mem := by
  have stage := Greedy.replay_represents A x full cut
  obtain ⟨v,done⟩ := placed (rep.stage _ stage) stage.independent high h live here
  exact ⟨v,done,done.result.outcome t full stage⟩

#print axioms Output.decision
#print axioms Output.outcome
#print axioms greedy
end CVPRelease.AdjCheck
