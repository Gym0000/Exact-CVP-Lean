import ExactCVP.ReleaseForestBoundStream

/-!
# Observing the live state at a cutoff

`Front.loop` returns only the emitted rows. For a consumer that also needs
the stopped dictionaries, `stopped` retains the state, count and ordered
edges of the same Boolean-store transitions. The equality below identifies
both projections with the online stream. No replay is needed to compute them.
-/

namespace CVPRelease.ForestBound

open CVP CVP.IntegerAveraging CVP.PairStream

variable {N n W : ℕ} (R : Rules (Vec n) (Vec n))

/-- The axiom-free executable loop implements the online cap, in input
budget then root budget order, for every integer-vector rule. -/
theorem loop_eq_capped (T C : ℕ) (xs : Cover.Batch N n) :
    Front.loop R T C initial xs = PairStream.capped R T C xs :=
  Front.loop_eq ..

/-- Keep the final state as well as the consumed count and the clipped
edge list. Both stopping checks precede the next call to `Front.advance`. -/
def stopped : ℕ → ℕ → Tree N (Vec n) (Vec n) → Cover.Batch N n →
    (ℕ × List (Edge N (Vec n) (Vec n))) × Tree N (Vec n) (Vec n)
  | 0, _, s, _ => ((0, []), s)
  | _ + 1, 0, s, _ => ((0, []), s)
  | _ + 1, _ + 1, s, [] => ((0, []), s)
  | T + 1, C + 1, s, a :: xs =>
    let p := Front.advance R (List.take (C + 1)) s a
    let q := stopped T (C + 1 - p.2.length) p.1 xs
    ((q.1.1 + 1, p.2 ++ q.1.2), q.2)

/-- The state projection includes the last insertion even if some partners
were omitted from its burst. The count and edges agree exactly with limited. -/
theorem stopped_eq (T C : ℕ) (s : Tree N (Vec n) (Vec n)) (xs : Cover.Batch N n) :
    stopped R T C s xs =
      (limited R T C s xs, (run (push R id) s (xs.take (limited R T C s xs).1)).1) := by
  induction T generalizing C s xs with
  | zero => rfl
  | succ T ih =>
    cases C with
    | zero => rfl
    | succ C =>
      cases xs with
      | nil => rfl
      | cons a xs =>
        simp only [stopped, Front.advance_eq, ih, limited, List.take_succ_cons, run, push_limit]

theorem stopped_loop (T C : ℕ) (s : Tree N (Vec n) (Vec n)) (xs : Cover.Batch N n) :
    (stopped R T C s xs).1.2.map (emit R) = Front.loop R T C s xs := by
  rw [stopped_eq, Front.loop_eq]

/-- Truncating the input fuel at any reached boundary consumes exactly
that many occurrences and recovers the corresponding live prefix state. -/
theorem stopped_prefix (T C : ℕ) (s : Tree N (Vec n) (Vec n)) (xs : Cover.Batch N n)
    (i : ℕ) (hi : i ≤ (stopped R T C s xs).1.1) :
    (stopped R i C s xs).1.1 = i ∧
      (stopped R i C s xs).2 = (run (Front.advance R id) s (xs.take i)).1 := by
  rw [stopped_eq] at hi ⊢
  have count : (limited R i C s xs).1 = i := by
    apply Nat.le_antisymm ((limited_bounds ..).1.trans (min_le_left ..))
    by_contra! lt
    have cond := (consumed_iff R T C s xs _).mp (lt.trans_le hi)
    exact (Nat.lt_irrefl _) ((consumed_iff R i C s xs _).mpr ⟨lt, cond.2⟩)
  simp only [count, Front.advance_eq, and_self]

variable {R} {T C : ℕ} {s : Tree N (Vec n) (Vec n)} {xs : Cover.Batch N n}

theorem LimitedFits.stopped_live (h : LimitedFits W R T C s xs)
    (i : ℕ) (hi : i ≤ (stopped R T C s xs).1.1) :
    Live W (stopped R i C s xs).2 := by
  rw [(stopped_prefix R T C s xs i hi).2]
  rw [stopped_eq] at hi
  exact h.front_live i hi

/-- Direct contract on the returned state and every retained edge, with
the input premise restricted to the executable count. -/
theorem stopped_fits (key : ℕ → Vec n → Vec n) (T C : ℕ) (hs : Live W s)
    (hx : BatchFits W (xs.take (stopped (IntegerTree.rules key) T C s xs).1.1)) :
    let p := stopped (IntegerTree.rules key) T C s xs
    Live W p.2 ∧ (∀ e ∈ p.1.2, PairFits W e.2.1 e.2.2) ∧
      ∀ z ∈ Front.loop (IntegerTree.rules key) T C s xs, Fits W z := by
  rw [stopped_eq] at hx ⊢
  have inv := limited_fits key T C hs (xs := xs) hx
  exact ⟨inv.live _ le_rfl, inv.edges, inv.loop⟩

#print axioms stopped
#print axioms loop_eq_capped
#print axioms stopped_eq
#print axioms stopped_loop
#print axioms stopped_prefix
#print axioms LimitedFits.stopped_live
#print axioms stopped_fits

end CVPRelease.ForestBound
