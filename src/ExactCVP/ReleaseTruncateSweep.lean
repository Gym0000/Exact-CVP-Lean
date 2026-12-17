import ExactCVP.ReleaseTruncateAnswer
import ExactCVP.ReleaseTranscript

/-!
# One optimal signed block suffices

A sweep samples the actual signed transcript law for each block, keeps a
best candidate and adds the elapsed solver times. Its success proof uses
one designated block. No condition is placed on the accuracy of the other
blocks. The per-block price covers the original solver calls only.
-/

namespace CVPRelease.Truncate

open LinftySVP.Algorithm CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum

variable {β : Type*} {N : ℕ}

/-- A returned point, if present, and the sum of the actual solver times. -/
structure Report (β : Type*) where
  answer : Option β
  time : ℕ

/-- A missing candidate cannot displace a present one. -/
def prefer (le : β → β → Bool) : Option β → Option β → Option β
  | none, y => y
  | x, none => x
  | some x, some y => if le x y then some x else some y

def combine (le : β → β → Bool) (r : Report β × Report β) : Report β :=
  ⟨prefer le r.1.answer r.2.answer, r.1.time + r.2.time⟩

/-- Correct comparisons preserve any downward-closed success event. -/
theorem prefer_good {le : β → β → Bool} {score : β → ℝ} {good : Set β}
    (cmp : ∀ x y, le x y = true ↔ score x ≤ score y)
    (down : ∀ x y, score x ≤ score y → y ∈ good → x ∈ good)
    (a b : Option β) (hit : a ∈ answered good ∨ b ∈ answered good) :
    prefer le a b ∈ answered good := by
  cases a with
  | none => exact hit.resolve_left (none_not_answered _)
  | some x =>
    cases b with
    | none => exact hit.resolve_right (none_not_answered _)
    | some y =>
      simp only [some_answered] at hit
      rw [prefer]
      split
      · next h => exact (some_answered ..).mpr (hit.elim id (down x y ((cmp x y).mp h)))
      · next h =>
        have hyx := (lt_of_not_ge (mt (cmp x y).mpr h)).le
        exact (some_answered ..).mpr (hit.elim (down y x hyx) id)

/-- Signed edge families in AB, BC, CA order and the actual answer decoded
at each position. -/
structure Task (N : ℕ) (β : Type*) where
  ab : Edge N
  bc : Edge N
  ca : Edge N
  point : Coord N → β

variable (hN : 0 < N) (j : Task N β)

/-- Keep the time of every state in the transcript, even on an inner abort. -/
def Task.report {P bits : ℕ} {σ : Type} (elapsed : σ → ℕ)
    (u : Transcript.Run P bits σ (Option (Coord N))) : Report β :=
  ⟨u.result.map j.point, (u.states.map elapsed).foldr Nat.add 0⟩

/-- The deterministic per-block upper bound from the signed trial analysis. -/
def Task.fee (T : ℕ → ℕ) (j : Task N β) : ℕ :=
  let h := height (encode j.ab j.bc j.ca)
  28 * h * Vote.repetitions (Signed.precision h) * T (padSize N h)

noncomputable section

variable (Z : Program) (T : ℕ → ℕ)

/-- Push forward the actual transcript, retaining both the answer and its time. -/
def Task.law (j : Task N β) (Z : Program) (T : ℕ → ℕ) (hN : 0 < N) : PMF (Report β) :=
  (Transcript.joint Z T hN j.ab j.bc j.ca).map (j.report fun s => s.time)

variable {Z T}

theorem Task.time_bound (calls : Signed.Calls Z T) (r : Report β)
    (hr : r ∈ (j.law Z T hN).support) : r.time ≤ j.fee T := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  have ht := (Transcript.joint_bounds calls hN j.ab j.bc j.ca hu).time_bound
  dsimp only at ht
  rw [List.sum_eq_foldr] at ht
  exact ht

/-- A deterministic property of the signed minimizer. No trial probability
is included in this condition. -/
def Task.optimal (j : Task N β) (good : Set β) : Prop :=
  ∀ q, Walk.First j.ab j.bc j.ca q → j.point q ∈ good

theorem Task.hit (calls : Signed.Calls Z T) {good : Set β} (best : j.optimal good) :
    2 / 3 ≤ ((j.law Z T hN).toOuterMeasure (Report.answer ⁻¹' answered good)).toReal := by
  obtain ⟨first, hit⟩ := Transcript.joint_hit calls hN j.ab j.bc j.ca
  rw [Task.law, PMF.toOuterMeasure_map_apply]
  refine hit.trans (ENNReal.toReal_mono (event_ne_top _ _) (MeasureTheory.OuterMeasure.mono _ ?_))
  intro u hu
  change u.result = some _ at hu
  change u.result.map j.point ∈ answered good
  rw [hu, Option.map_some, some_answered]
  exact best _ first

/-- The joint law of two sequential independent samples. -/
def pairLaw {α γ : Type*} (p : PMF α) (q : PMF γ) : PMF (α × γ) :=
  p.bind fun a => q.map (a, ·)

theorem pairLaw_fst {α γ : Type*} (p : PMF α) (q : PMF γ) :
    (pairLaw p q).map Prod.fst = p := by
  rw [pairLaw, PMF.map_bind]
  simp only [PMF.map_comp]
  change (p.bind fun a => q.map (Function.const γ a)) = p
  simp

theorem pairLaw_snd {α γ : Type*} (p : PMF α) (q : PMF γ) :
    (pairLaw p q).map Prod.snd = q := by
  rw [pairLaw, PMF.map_bind]
  simp only [PMF.map_comp]
  change (p.bind fun _ => q.map id) = q
  rw [PMF.map_id, PMF.bind_const]

/-- Evaluate all blocks. The comparison needs only the two returned answers. -/
def sweep (Z : Program) (T : ℕ → ℕ) (hN : 0 < N) (le : β → β → Bool) :
    List (Task N β) → PMF (Report β)
  | [] => PMF.pure ⟨none, 0⟩
  | b :: bs => (pairLaw (b.law Z T hN) (sweep Z T hN le bs)).map (combine le)

variable {le : β → β → Bool} {score : β → ℝ} {good : Set β}

/-- All realized solver times add up, without conditioning on any hit. -/
theorem sweep_time (calls : Signed.Calls Z T) (jobs : List (Task N β)) (r : Report β)
    (hr : r ∈ (sweep Z T hN le jobs).support) :
    r.time ≤ (jobs.map (Task.fee T)).sum := by
  induction jobs generalizing r with
  | nil =>
    rw [sweep, PMF.mem_support_pure_iff] at hr
    subst r
    exact Nat.le_refl 0
  | cons b bs ih =>
    rw [sweep, PMF.mem_support_map_iff] at hr
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hr
    obtain ⟨x', hx', hy⟩ := (PMF.mem_support_bind_iff ..).mp hxy
    obtain ⟨y', hy', he⟩ := (PMF.mem_support_map_iff ..).mp hy
    cases he
    exact Nat.add_le_add (b.time_bound hN calls _ hx') (ih _ hy')

/-- A single optimal block may occur anywhere in the sweep. The proof
takes a marginal at each step and never multiplies success probabilities. -/
theorem sweep_hit (calls : Signed.Calls Z T)
    (cmp : ∀ x y, le x y = true ↔ score x ≤ score y)
    (down : ∀ x y, score x ≤ score y → y ∈ good → x ∈ good)
    (jobs : List (Task N β)) (one : ∃ b ∈ jobs, b.optimal good) :
    2 / 3 ≤ ((sweep Z T hN le jobs).toOuterMeasure (Report.answer ⁻¹' answered good)).toReal := by
  induction jobs with
  | nil => simp at one
  | cons b bs ih =>
    rw [sweep, PMF.toOuterMeasure_map_apply]
    obtain ⟨j, hj, best⟩ := one
    rcases List.mem_cons.mp hj with rfl | tail
    · refine (j.hit hN calls best).trans (ENNReal.toReal_mono (event_ne_top _ _)
        (marginal_le _ Prod.fst _ (pairLaw_fst ..) ?_))
      exact fun r _ hr => prefer_good cmp down r.1.answer r.2.answer (.inl hr)
    · refine (ih ⟨j, tail, best⟩).trans (ENNReal.toReal_mono (event_ne_top _ _)
        (marginal_le _ Prod.snd _ (pairLaw_snd ..) ?_))
      exact fun r _ hr => prefer_good cmp down r.1.answer r.2.answer (.inr hr)

end

#print axioms Report
#print axioms Task
#print axioms prefer
#print axioms combine
#print axioms Task.report
#print axioms Task.fee
#print axioms prefer_good
#print axioms Task.time_bound
#print axioms Task.law
#print axioms Task.optimal
#print axioms Task.hit
#print axioms pairLaw
#print axioms pairLaw_fst
#print axioms pairLaw_snd
#print axioms sweep
#print axioms sweep_time
#print axioms sweep_hit

end CVPRelease.Truncate
