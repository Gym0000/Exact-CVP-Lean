import ExactCVP.ReleaseForestCostHistory

/-!
# Finite tape semantics and the stack of requested block lengths

Feed a finite list to the actual polymorphic recursion. Requests are
recorded in reverse chronological order. The total supplier pads an
undersized list with false. Every supported history also has an exact
unpadded realization, with an arbitrary unused suffix.
-/

namespace CVPRelease.ForestCost

open CVP CVP.IntegerAveraging

abbrev Feed := List Bool × List ℕ

/-- A finite source with an explicit log of the lengths it was asked for. -/
def capture : RecPlan.SupplyBits (StateM Feed) :=
  fun L st =>
    (fun i => if hi : i.val < st.1.length then st.1.get ⟨i.val, hi⟩ else false,
      st.1.drop L, L :: st.2)

variable {p n b f L : ℕ} {C : Call p} {u : ℚ} {ys : C.Output n} {ss : List Slot}

theorem capture_append (x : Front.Bits L) (tail : List Bool) (prior : List ℕ) :
    capture L (List.ofFn x ++ tail, prior) = (x, tail, L :: prior) := by
  apply Prod.ext
  · funext i
    dsimp only [capture]
    have hi : i.val < (List.ofFn x).length := by rw [List.length_ofFn]; exact i.isLt
    have h : i.val < (List.ofFn x ++ tail).length :=
      hi.trans_le (by rw [List.length_append]; exact Nat.le_add_right ..)
    rw [dite_eq_left h, List.get_eq_getElem, List.getElem_append_left hi, List.getElem_ofFn]
  · change ((List.ofFn x ++ tail).drop L, L :: prior) = _
    rw [List.drop_append_of_le_length (by rw [List.length_ofFn]),
      List.drop_eq_nil_of_le (by rw [List.length_ofFn]), List.nil_append]

/-- Applying the original recursion to a concrete input state. -/
def Call.run (C : Call p) (n b f : ℕ) (tape : List Bool) (prior : List ℕ) :=
  C.eval capture n b f (tape, prior)

theorem Call.run_stop (move : (C.step n).variance = none) (tape : List Bool) (prior : List ℕ) :
    C.run n b (f+1) tape prior = ([fun _ => 0], tape, prior) := by
  rw [run, eval_stop _ move]
  rfl

theorem Call.run_step (move : (C.step n).variance = some u) (tape : List Bool) (prior : List ℕ) :
    C.run n b (f+1) tape prior =
      let D := C.child n u
      let h := D.run n b f tape prior
      let z := capture (D.request n b h.1) h.2
      (D.result n b (C.scale n) h.1 z.1, z.2) := by
  rw [run, eval_step _ move]
  rfl

/-- All computed logs, even from short sources, describe actual finite
blocks. Padding merely provides a particular choice for their last bits. -/
theorem run_history (C : Call p) (n b f : ℕ) (tape : List Bool) (prior : List ℕ) :
    ∃ ss, History n b f C (C.run n b f tape prior).1 ss ∧
      (C.run n b f tape prior).2 =
        (tape.drop (total Slot.fresh ss), ss.map Slot.fresh ++ prior) := by
  induction f generalizing C with
  | zero => exact ⟨[], .exhausted _, rfl⟩
  | succ f ih =>
    cases move : (C.step n).variance with
    | none =>
      rw [Call.run_stop move]
      exact ⟨[], .stop move, rfl⟩
    | some u =>
      let D := C.child n u
      let h := D.run n b f tape prior
      let L := D.request n b h.1
      obtain ⟨ss, prev, eq⟩ := ih D
      rw [Call.run_step move]
      refine ⟨_, .emit move prev (capture L h.2).1, ?_⟩
      change (h.2.1.drop L, L :: h.2.2) =
        (tape.drop (L + total Slot.fresh ss), L :: (ss.map Slot.fresh ++ prior))
      change h.2 = _ at eq
      rw [eq]
      dsimp only
      rw [List.drop_drop, Nat.add_comm]

/-- A witness consumes exactly the sum of its logged lengths. Every
suffix and every pre-existing log are preserved verbatim. -/
theorem History.replay (h : History n b f C ys ss) :
    ∃ tape : List Bool, tape.length = total Slot.fresh ss ∧
      ∀ tail prior, C.run n b f (tape ++ tail) prior = (ys, tail, ss.map Slot.fresh ++ prior) := by
  induction h with
  | exhausted => exact ⟨[], rfl, fun _ _ => rfl⟩
  | stop move => exact ⟨[], rfl, fun _ _ => Call.run_stop move ..⟩
  | @emit f D u xs logs move _ x ih =>
    obtain ⟨tape, len, rec⟩ := ih
    refine ⟨tape ++ List.ofFn x, ?_, ?_⟩
    · rw [List.length_append, List.length_ofFn, len, total_cons, Nat.add_comm]
      rfl
    · intro tail prior
      rw [List.append_assoc, Call.run_step move]
      dsimp only
      rw [rec]
      dsimp only
      rw [capture_append]
      rfl

/-- An excess reservation can be filled arbitrarily. This formulation
makes the finite support cardinality bound independent of the schedule
of adaptive tape lengths. -/
theorem History.padded (h : History n b f C ys ss) (hl : total Slot.fresh ss ≤ L) :
    ∃ x : Front.Bits L, C.run n b f (List.ofFn x) [] =
      (ys, List.replicate (L - total Slot.fresh ss) false, ss.map Slot.fresh) := by
  obtain ⟨tape, len, rec⟩ := h.replay
  let tail := List.replicate (L - total Slot.fresh ss) false
  have he : (tape ++ tail).length = L := by
    rw [List.length_append, len, show tail.length = L - total Slot.fresh ss from
      List.length_replicate, Nat.add_sub_of_le hl]
  have realize {l : ℕ} (z : List Bool) (e : z.length = l) : ∃ x : Front.Bits l, List.ofFn x = z := by
    subst l
    exact ⟨z.get, List.ofFn_get z⟩
  obtain ⟨x, hx⟩ := realize _ he
  exact ⟨x, by rw [hx, rec, List.append_nil]⟩

#print axioms capture
#print axioms Call.run
#print axioms capture_append
#print axioms run_history
#print axioms History.replay
#print axioms History.padded
#print axioms Feed
#print axioms Call.run_stop
#print axioms Call.run_step

end CVPRelease.ForestCost
