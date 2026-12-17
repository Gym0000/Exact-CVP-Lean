import ExactCVP.ReleaseForestCostTape

/-!
# Executable accounting and erasure

The observer returns the list of slot measurements along with the original
answer. It makes precisely one recursive call and one adaptive supply
request in the successor case. Its extra observations are mathematical
instrumentation. Erasure holds for any lawful monad, including the supplied
PMF and concrete finite state readers.
-/

namespace CVPRelease.ForestCost

open CVP CVP.IntegerAveraging

variable {p n b f : ℕ} {C : Call p} {u : ℚ} {ys : C.Output n} {ss : List Slot}
variable {M : Type → Type} [Monad M]

/-- Evaluate an emit and push its measurements above the child log. -/
def Call.push (D : Call p) (n b : ℕ) (q : ℚ) (z : D.Output n × List Slot)
    (x : Front.Bits (D.request n b z.1)) : List (Vec D.rank) × List Slot :=
  let level := D.measured n b q z.1 x
  (level.1, level.2 :: z.2)

/-- The counted counterpart of grow, with exactly the same supply interface. -/
def observe (supply : RecPlan.SupplyBits M) (n b : ℕ) :
    ℕ → (D : Call p) → M (D.Output n × List Slot)
  | 0, _ => pure ([], [])
  | f+1, D =>
    match (D.step n).variance with
    | none => pure ([fun _ => 0], [])
    | some u =>
      let E := D.child n u
      observe supply n b f E >>= fun z =>
        E.push n b (D.scale n) z <$> supply (E.request n b z.1)

theorem observe_stop (supply : RecPlan.SupplyBits M) (move : (C.step n).variance = none) :
    observe supply n b (f+1) C = pure ([fun _ => 0], []) := by
  rw [observe, move]

theorem observe_step (supply : RecPlan.SupplyBits M) (move : (C.step n).variance = some u) :
    observe supply n b (f+1) C =
      (observe supply n b f (C.child n u) >>= fun z =>
        (C.child n u).push n b (C.scale n) z <$> supply ((C.child n u).request n b z.1)) := by
  rw [observe, move]
  rfl

theorem erase [LawfulMonad M] (supply : RecPlan.SupplyBits M) (n b f : ℕ) (C : Call p) :
    Prod.fst <$> observe supply n b f C = C.eval supply n b f := by
  induction f generalizing C with
  | zero =>
    rw [observe, map_pure]
    rfl
  | succ f ih =>
    cases move : (C.step n).variance with
    | none =>
      rw [observe_stop _ move, Call.eval_stop _ move, map_pure]
    | some u =>
      rw [observe_step _ move, Call.eval_step _ move, ← ih (C.child n u)]
      erw [← bind_pure_comp, bind_assoc]
      simp only [← bind_pure_comp, bind_assoc, pure_bind]
      apply congrArg (Bind.bind (observe supply n b f (C.child n u)))
      funext z
      erw [bind_assoc]
      apply congrArg (Bind.bind (supply ((C.child n u).request n b z.1)))
      funext x
      exact pure_bind _ _

/-- Erasing measurements is equality of computations. In particular the
table marginal has exactly the prescribed probability distribution. -/
theorem erase_build [LawfulMonad M] (supply : RecPlan.SupplyBits M) (n b : ℕ) (C : Call p) :
    Prod.fst <$> observe supply n b (C.rank+1) C =
      RecPlan.build supply n b C.basis C.target C.variance :=
  erase supply n b _ C

theorem History.observed (h : History n b f C ys ss) :
    (ys, ss) ∈ (observe RecPlan.fair n b f C).support := by
  induction h with
  | exhausted => exact (PMF.mem_support_pure_iff ..).mpr rfl
  | stop move =>
    rw [observe_stop _ move]
    exact (PMF.mem_support_pure_iff ..).mpr rfl
  | emit move _ x ih =>
    rw [observe_step _ move]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨_, ih,
      (PMF.mem_support_map_iff ..).mpr ⟨x, TableRows.uniform_mem x, rfl⟩⟩

theorem observed_history {z : C.Output n × List Slot}
    (h : z ∈ (observe RecPlan.fair n b f C).support) : History n b f C z.1 z.2 := by
  induction f generalizing C with
  | zero =>
    have e : z = ([], []) := (PMF.mem_support_pure_iff ..).mp h
    subst z
    exact .exhausted _
  | succ f ih =>
    cases move : (C.step n).variance with
    | none =>
      rw [observe_stop _ move] at h
      have e : z = ([fun _ => 0], []) := (PMF.mem_support_pure_iff ..).mp h
      subst z
      exact .stop move
    | some u =>
      rw [observe_step _ move] at h
      obtain ⟨old, hold, hz⟩ := (PMF.mem_support_bind_iff ..).mp h
      obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      exact .emit move (ih hold) x

theorem observed_iff :
    (ys, ss) ∈ (observe RecPlan.fair n b f C).support ↔ History n b f C ys ss :=
  ⟨observed_history, History.observed⟩

/-- The observed history and the independent state log agree on every
finite input, including inputs where padding is used. -/
theorem observe_capture (n b f : ℕ) (C : Call p) (tape : List Bool) (prior : List ℕ) :
    let z := observe capture n b f C (tape, prior)
    History n b f C z.1.1 z.1.2 ∧
      z.2 = (tape.drop (total Slot.fresh z.1.2), z.1.2.map Slot.fresh ++ prior) := by
  induction f generalizing C with
  | zero => exact ⟨.exhausted _, rfl⟩
  | succ f ih =>
    cases move : (C.step n).variance with
    | none =>
      rw [observe_stop _ move]
      exact ⟨.stop move, rfl⟩
    | some u =>
      rw [observe_step _ move]
      let D := C.child n u
      let old := observe capture n b f D (tape, prior)
      let L := D.request n b old.1.1
      obtain ⟨prev, eq⟩ := ih D
      refine ⟨.emit move prev (capture L old.2).1, ?_⟩
      change (old.2.1.drop L, L :: old.2.2) =
        (tape.drop (L + total Slot.fresh old.1.2), L :: (old.1.2.map Slot.fresh ++ prior))
      change old.2 = _ at eq
      rw [eq]
      dsimp only
      rw [List.drop_drop, Nat.add_comm]

/-- Replay recovers the very same observations as well as the answer. -/
theorem History.replay_observed (h : History n b f C ys ss) :
    ∃ tape : List Bool, tape.length = total Slot.fresh ss ∧ ∀ tail prior,
      observe capture n b f C (tape ++ tail, prior) = ((ys, ss), tail, ss.map Slot.fresh ++ prior) := by
  induction h with
  | exhausted => exact ⟨[], rfl, fun _ _ => rfl⟩
  | stop move =>
    refine ⟨[], rfl, fun tail prior => ?_⟩
    rw [observe_stop _ move]
    rfl
  | @emit f D u xs logs move _ x ih =>
    obtain ⟨tape, len, replay⟩ := ih
    refine ⟨tape ++ List.ofFn x, ?_, ?_⟩
    · rw [List.length_append, List.length_ofFn, len, total_cons, Nat.add_comm]
      rfl
    · intro tail prior
      rw [List.append_assoc, observe_step _ move]
      change (let z := observe capture n b f (D.child n u) (tape ++ _, prior)
              let a := capture ((D.child n u).request n b z.1.1) z.2
              ((D.child n u).push n b (D.scale n) z.1 a.1, a.2)) = _
      rw [replay]
      dsimp only
      rw [capture_append]
      rfl

#print axioms Call.push
#print axioms observe
#print axioms erase
#print axioms erase_build
#print axioms observed_iff
#print axioms observe_capture
#print axioms History.replay_observed
#print axioms observe_stop
#print axioms observe_step
#print axioms History.observed
#print axioms observed_history

end CVPRelease.ForestCost
