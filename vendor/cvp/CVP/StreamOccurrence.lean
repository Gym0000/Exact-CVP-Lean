module

public import CVP.PairStream

public section

namespace CVP.StreamRunner

variable {σ α β : Type*}

open CVP.PairStream

-- (i) Invariant preservation and output safety.
theorem run_safe
    (step : σ → α → σ × List β)
    (Inv : σ → Prop) (good : β → Prop)
    (hstep : ∀ s x, Inv s →
      Inv (step s x).1 ∧ ∀ b ∈ (step s x).2, good b)
    (s : σ) (xs : List α) (hs : Inv s) :
    Inv (run step s xs).1 ∧
      ∀ b ∈ (run step s xs).2, good b := by
  induction xs generalizing s with
  | nil =>
    simpa [run] using hs
  | cons x xs ih =>
    obtain ⟨ht, hout⟩ := hstep s x hs
    obtain ⟨hfinal, hrest⟩ := ih (step s x).1 ht
    refine ⟨hfinal, ?_⟩
    intro b hb
    change b ∈ (step s x).2 ++
      (run step (step s x).1 xs).2 at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hout b hb
    · exact hrest b hb

-- Structural length split at the boundary between a and c.
private theorem split_occurrence
    (a c l : List β) (b : β) (r : List β)
    (h : a ++ c = l ++ b :: r) :
    (∃ v, a = l ++ b :: v ∧ r = v ++ c) ∨
    (∃ k, c = k ++ b :: r ∧ l = a ++ k) := by
  induction a generalizing l with
  | nil =>
    exact Or.inr ⟨l, by simpa using h, by simp⟩
  | cons y ys ih =>
    cases l with
    | nil =>
      change y :: (ys ++ c) = b :: r at h
      obtain ⟨hy, hr⟩ := List.cons.inj h
      subst y
      exact Or.inl ⟨ys, rfl, hr.symm⟩
    | cons z zs =>
      change y :: (ys ++ c) = z :: (zs ++ b :: r) at h
      obtain ⟨hy, ht⟩ := List.cons.inj h
      subst z
      rcases ih zs ht with ⟨v, hv, hr⟩ | ⟨k, hk, hl⟩
      · exact Or.inl ⟨v, congrArg (List.cons y) hv, hr⟩
      · exact Or.inr ⟨k, hk, congrArg (List.cons y) hl⟩

-- (ii) Exact provenance of an output occurrence.
theorem run_occurrence
    (step : σ → α → σ × List β)
    (s : σ) (xs : List α) (l : List β) (b : β) (r : List β)
    (h : (run step s xs).2 = l ++ b :: r) :
    ∃ (pre : List α) (x : α) (post : List α) (u v : List β),
      xs = pre ++ x :: post ∧
      let p := run step s pre
      let t := step p.1 x
      t.2 = u ++ b :: v ∧
      l = p.2 ++ u ∧
      r = v ++ (run step t.1 post).2 := by
  induction xs generalizing s l with
  | nil =>
    simp [run] at h
  | cons x xs ih =>
    change (step s x).2 ++ (run step (step s x).1 xs).2 =
      l ++ b :: r at h
    rcases split_occurrence _ _ _ _ _ h with
      ⟨v, hv, hr⟩ | ⟨k, hk, hl⟩
    · -- The occurrence belongs to the current step.
      exact ⟨[], x, xs, l, v, rfl, hv, rfl, hr⟩
    · -- The occurrence belongs to a later step.
      obtain ⟨pre, y, post, u, v, he, ht, hu, hv⟩ :=
        ih (step s x).1 k hk
      refine ⟨x :: pre, y, post, u, v, ?_, ht, ?_, hv⟩
      · exact congrArg (List.cons x) he
      · change l = ((step s x).2 ++
          (run step (step s x).1 pre).2) ++ u
        rw [hl, hu, List.append_assoc]

end CVP.StreamRunner
