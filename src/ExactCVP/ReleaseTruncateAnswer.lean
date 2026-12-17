import ExactCVP.ReleaseTruncateBound

/-!
# Returning answers and using only one successful marginal

Timeout and an inner abort both give a missing answer. The unreduced cut
law still distinguishes these two outcomes and retains the actual path.
-/

namespace CVPRelease.Truncate

variable {Ω α β γ : Type*}

/-- An answer must be present and satisfy the requested predicate. -/
def answered (good : Set β) : Set (Option β) := {o | ∃ y ∈ good, o = some y}

@[simp] theorem some_answered (good : Set β) (y : β) :
    some y ∈ answered good ↔ y ∈ good := by
  simp [answered]

@[simp] theorem none_not_answered (good : Set β) : none ∉ answered good := by
  simp [answered]

/-- Forget the draw and any auxiliary record. Propagate both kinds of failure. -/
def answerOf (extract : Ω → α → Option β) : Option (Ω × α) → Option β
  | none => none
  | some (ω, a) => extract ω a

/-- A single marginal of an arbitrary joint law can certify an event.
The implication is required only on supported records. -/
theorem marginal_le (p : PMF α) (pick : α → β) (q : PMF β)
    (marginal : p.map pick = q) {s : Set β} {t : Set α}
    (sufficient : ∀ a ∈ p.support, pick a ∈ s → a ∈ t) :
    q.toOuterMeasure s ≤ p.toOuterMeasure t := by
  rw [← marginal, PMF.toOuterMeasure_map_apply]
  exact p.toOuterMeasure_mono fun a ha => sufficient a ha.2 ha.1

variable [Fintype Ω] [Nonempty Ω] {B : ℕ} {cost : Ω → ℕ} {win : Ω → Prop}
  (attempt : Ω → PMF α) (extract : Ω → α → Option β) (good : Set β)

/-- The output PMF contains actual answers, with no success flag supplied by a caller. -/
noncomputable def answerLaw (B : ℕ) (cost : Ω → ℕ) (attempt : Ω → PMF α)
    (extract : Ω → α → Option β) : PMF (Option β) :=
  (cut B cost attempt).map (answerOf extract)

theorem answer_mass :
    (answerLaw B cost attempt extract).toOuterMeasure (answered good) =
      (cut B cost attempt).toOuterMeasure (hits fun ω => extract ω ⁻¹' answered good) := by
  rw [answerLaw, PMF.toOuterMeasure_map_apply]
  congr 1
  ext r
  rcases r with _ | ⟨ω, a⟩
  · simp [answerOf]
  · rfl

theorem mem_answer_iff (y : β) :
    some y ∈ (answerLaw B cost attempt extract).support ↔
      ∃ ω, cost ω ≤ 16 * B ∧ ∃ a ∈ (attempt ω).support, extract ω a = some y := by
  rw [answerLaw, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨_ | ⟨ω, a⟩, h, eq⟩
    · cases eq
    · obtain ⟨le, ha⟩ := (mem_cut_iff _ _ _ _ _).mp h
      exact ⟨ω, le, a, ha, eq⟩
  · rintro ⟨ω, le, a, ha, eq⟩
    exact ⟨some (ω, a), (mem_cut_iff _ _ _ _ _).mpr ⟨le, ha⟩, eq⟩

/-- The returned answer has the same probability guarantee as the underlying event. -/
theorem Accounting.answers (h : Accounting B cost win)
    (trial : ∀ ω, win ω →
      2 / 3 ≤ ((attempt ω).toOuterMeasure (extract ω ⁻¹' answered good)).toReal) :
    7 / 24 ≤ ((answerLaw B cost attempt extract).toOuterMeasure (answered good)).toReal := by
  rw [answer_mass]
  exact h.two_thirds attempt _ trial

/-- For each covering draw, choose one trial before seeing its outcome.
The other components can be arbitrarily correlated with the chosen trial. -/
theorem Accounting.one_marginal (h : Accounting B cost win)
    (one : ∀ ω, win ω → ∃ (pick : α → γ) (q : PMF γ) (s : Set γ),
      (attempt ω).map pick = q ∧ 2 / 3 ≤ (q.toOuterMeasure s).toReal ∧
      ∀ a ∈ (attempt ω).support, pick a ∈ s → extract ω a ∈ answered good) :
    7 / 24 ≤ ((answerLaw B cost attempt extract).toOuterMeasure (answered good)).toReal := by
  refine h.answers attempt extract good fun ω hw => ?_
  obtain ⟨pick, q, s, eq, hit, enough⟩ := one ω hw
  exact hit.trans (ENNReal.toReal_mono (event_ne_top _ _)
    (marginal_le _ pick q eq fun a ha hs => enough a ha hs))

#print axioms answerOf
#print axioms answered
#print axioms some_answered
#print axioms none_not_answered
#print axioms answerLaw
#print axioms marginal_le
#print axioms answer_mass
#print axioms mem_answer_iff
#print axioms Accounting.answers
#print axioms Accounting.one_marginal

end CVPRelease.Truncate
