import ExactCVP.ReleaseForestBoundClimb

/-!
# The two cutoffs of the online stream

The first component of `PairStream.limited` counts consumed records. Its
second component may stop partway through the last root burst. The state
after a consumed prefix is recovered by replaying just that prefix, since
`push_limit` preserves the full state, including the last insertion.
-/

namespace CVPRelease.ForestBound

open CVP CVP.IntegerAveraging CVP.PairStream

section Replay

variable {N : ℕ} {α κ : Type*} [DecidableEq κ] (R : Rules α κ)

/-- Replay the inspected records only. This uses the two-budget recursion
with the opposite-bucket limiter of `PairStream.push`. -/
theorem limited_replay (T C : ℕ) (s : Tree N α κ) (xs : List (Record N α)) :
    limited R T C s (xs.take (limited R T C s xs).1) = limited R T C s xs := by
  induction T generalizing C s xs with
  | zero => rfl
  | succ T ih =>
    cases C with
    | zero => rfl
    | succ C =>
      cases xs with
      | nil => rfl
      | cons a xs => simp only [limited, List.take_succ_cons, ih]

/-- The exact ordered edge prefix, even if the last burst overfills the cap. -/
theorem limited_edges (T C : ℕ) (s : Tree N α κ) (xs : List (Record N α)) :
    (limited R T C s xs).2 =
      (run (push R id) s (xs.take (limited R T C s xs).1)).2.take C := by
  have ht := (limited_bounds R T C s xs).1.trans (min_le_left ..)
  have h := limited_exact R T C s (xs.take (limited R T C s xs).1)
  rwa [limited_replay, List.take_take, min_eq_right ht] at h

/-- Split at any consumed prefix. The continuation starts in exactly the
state of the unrestricted replay. Subtraction saturates at the last burst. -/
theorem limited_split (T C : ℕ) (s : Tree N α κ) (pre post : List (Record N α))
    (h : pre.length ≤ (limited R T C s (pre ++ post)).1) :
    let p := run (push R id) s pre
    let q := limited R (T - pre.length) (C - p.2.length) p.1 post
    limited R T C s (pre ++ post) = (pre.length + q.1, p.2.take C ++ q.2) := by
  induction pre generalizing T C s with
  | nil => simp [run]
  | cons a pre ih =>
    cases T with
    | zero => simp [limited] at h
    | succ T =>
      cases C with
      | zero => simp [limited] at h
      | succ C =>
        have cut (b l : ℕ) : b - min b l = b - l := by omega
        simp only [List.cons_append, List.length_cons, limited, push_limit, List.length_take,
          cut, Nat.succ_le_succ_iff] at h ⊢
        rw [ih _ _ _ h]
        simp only [run, List.take_append, List.append_assoc, List.length_append,
          Nat.succ_sub_succ_eq_sub, Nat.sub_sub, Nat.succ_add]

/-- Before any genuinely consumed occurrence both counters still have room. -/
theorem before_consumed (T C : ℕ) (s : Tree N α κ) (pre post : List (Record N α))
    (h : pre.length < (limited R T C s (pre ++ post)).1) :
    pre.length < T ∧ (run (push R id) s pre).2.length < C := by
  refine ⟨h.trans_le ((limited_bounds ..).1.trans (min_le_left ..)), ?_⟩
  rw [limited_split R T C s pre post h.le] at h
  by_contra! full
  rw [Nat.sub_eq_zero_of_le full] at h
  cases he : T - pre.length <;> simp [he, limited] at h

/-- Zero-based occurrence test. A record is read exactly when the input
budget permits it and the preceding bursts have not exhausted the cap. -/
theorem consumed_iff (T C : ℕ) (s : Tree N α κ) (xs : List (Record N α)) (i : ℕ) :
    i < (limited R T C s xs).1 ↔
      i < T ∧ i < xs.length ∧ (run (push R id) s (xs.take i)).2.length < C := by
  have h := limited_bounds R T C s xs
  constructor
  · intro hi
    obtain ⟨ht, hl⟩ := lt_min_iff.mp (hi.trans_le h.1)
    refine ⟨ht, hl, (before_consumed R T C s (xs.take i) (xs.drop i) ?_).2⟩
    rwa [List.take_append_drop, List.length_take, min_eq_left hl.le]
  · rintro ⟨ht, hl, hc⟩
    by_contra! le
    have full := h.2.2.resolve_left (by omega)
    have sub := List.take_prefix (limited R T C s xs).1 (xs.take i)
    rw [List.take_take, min_eq_left le] at sub
    have bound := (run_prefix (push R id) s sub).length_le
    rw [limited_edges, List.length_take] at full
    omega

end Replay

variable {N n W T C : ℕ} {s : Tree N (Vec n) (Vec n)} {xs : Cover.Batch N n}
    {key : ℕ → Vec n → Vec n} {R : Rules (Vec n) (Vec n)}

theorem BatchFits.shorter {i j : ℕ} (h : BatchFits W (xs.take j)) (le : i ≤ j) :
    BatchFits W (xs.take i) := by
  simpa only [List.take_take, min_eq_left le] using h.take i

/-- The invariant exposes every intermediate dictionary, every actual
climb and its matches, and exactly the emitted edges. The final prefix
state includes the record that may have exhausted the root budget. -/
structure LimitedFits (W : ℕ) (R : Rules (Vec n) (Vec n)) (T C : ℕ)
    (s : Tree N (Vec n) (Vec n)) (xs : Cover.Batch N n) : Prop where
  consumed : BatchFits W (xs.take (limited R T C s xs).1)
  live : ∀ i ≤ (limited R T C s xs).1, Live W (run (push R id) s (xs.take i)).1
  steps : ∀ pre a post, xs = pre ++ a :: post → pre.length < (limited R T C s xs).1 →
    let p := run (push R id) s pre
    pre.length < T ∧ p.2.length < C ∧
      StepFits W R p.1 a (push R (List.take (C - p.2.length)) p.1 a)
  edges : ∀ e ∈ (limited R T C s xs).2, PairFits W e.2.1 e.2.2
  outputs : ∀ z ∈ (limited R T C s xs).2.map (emit R), Fits W z

/-- Only values actually consumed are required to fit. The starting tree
can be any live state, even with pending values on both sides at the root. -/
theorem limited_fits (key : ℕ → Vec n → Vec n) (T C : ℕ) (hs : Live W s)
    (hx : BatchFits W (xs.take (limited (IntegerTree.rules key) T C s xs).1)) :
    LimitedFits W (IntegerTree.rules key) T C s xs := by
  have sub : ∀ ys : List (Vec n), id ys ⊆ ys := fun _ _ h => h
  have edges : ∀ e ∈ (limited (IntegerTree.rules key) T C s xs).2,
      PairFits W e.2.1 e.2.2 := by
    intro e he
    rw [limited_edges] at he
    exact (run_fits key sub hs hx).2 e ((List.take_prefix ..).subset he)
  refine ⟨hx, fun i hi => (run_fits key sub hs (hx.shorter hi)).1, ?_, edges, ?_⟩
  · rintro pre a post rfl hi
    have room := before_consumed (IntegerTree.rules key) T C s pre (a :: post) hi
    have hp := hx.shorter hi.le
    rw [List.take_left] at hp
    have ha := hx.shorter (i := pre.length + 1) hi
    rw [List.take_append, List.take_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left,
      List.take_succ_cons, List.take_zero] at ha
    exact ⟨room.1, room.2, push_take_fits key _ (run_fits key sub hs hp).1
      (ha a (List.mem_append_right _ List.mem_cons_self))⟩
  · intro z hz
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
    exact (edges e he).average

/-- The complete state and transition bounds on the actual Boolean-store loop. -/
theorem LimitedFits.advance (h : LimitedFits W R T C s xs) (pre : Cover.Batch N n)
    (a : Record N (Vec n)) (post : Cover.Batch N n) (eq : xs = pre ++ a :: post)
    (hi : pre.length < (limited R T C s xs).1) :
    let p := run (Front.advance R id) s pre
    pre.length < T ∧ p.2.length < C ∧
      StepFits W R p.1 a (Front.advance R (List.take (C - p.2.length)) p.1 a) := by
  simp only [Front.advance_eq]
  exact h.steps pre a post eq hi

theorem LimitedFits.loop (h : LimitedFits W R T C s xs) :
    ∀ z ∈ Front.loop R T C s xs, Fits W z := by
  rw [Front.loop_eq]
  exact h.outputs

theorem LimitedFits.front_live (h : LimitedFits W R T C s xs) (i : ℕ)
    (hi : i ≤ (limited R T C s xs).1) :
    Live W (run (Front.advance R id) s (xs.take i)).1 := by
  rw [Front.advance_eq]
  exact h.live i hi

/-- The executable continuation at a consumed prefix, with the same
unspent counters and ordered output as in the stream specification. -/
theorem loop_split (R : Rules (Vec n) (Vec n)) (T C : ℕ) (s : Tree N (Vec n) (Vec n))
    (pre post : Cover.Batch N n) (h : pre.length ≤ (limited R T C s (pre ++ post)).1) :
    let p := run (Front.advance R id) s pre
    Front.loop R T C s (pre ++ post) =
      (p.2.take C).map (emit R) ++ Front.loop R (T - pre.length) (C - p.2.length) p.1 post := by
  rw [Front.advance_eq, Front.loop_eq, limited_split R T C s pre post h]
  simp only [Front.loop_eq, List.map_append]

theorem capped_invariant (key : ℕ → Vec n → Vec n) (T C : ℕ) (hx : BatchFits W xs) :
    LimitedFits W (IntegerTree.rules key) T C initial xs :=
  limited_fits key T C live_initial (hx.take _)

/-- Every occurrence of the clipped output is bounded, even with an
arbitrary suffix after the inspected records. -/
theorem capped_of_consumed (key : ℕ → Vec n → Vec n) (T C : ℕ)
    (hx : BatchFits W (xs.take (limited (IntegerTree.rules key) T C initial xs).1)) :
    ∀ z ∈ PairStream.capped (IntegerTree.rules key) T C xs, Fits W z :=
  (limited_fits key T C live_initial hx).outputs

theorem capped (key : ℕ → Vec n → Vec n) (T C : ℕ) (hx : BatchFits W xs) :
    ∀ z ∈ PairStream.capped (IntegerTree.rules key) T C xs, Fits W z :=
  (capped_invariant key T C hx).outputs

#print axioms limited_replay
#print axioms limited_edges
#print axioms limited_split
#print axioms before_consumed
#print axioms consumed_iff
#print axioms BatchFits.shorter
#print axioms LimitedFits
#print axioms limited_fits
#print axioms LimitedFits.advance
#print axioms LimitedFits.loop
#print axioms LimitedFits.front_live
#print axioms loop_split
#print axioms capped_invariant
#print axioms capped_of_consumed
#print axioms capped

end CVPRelease.ForestBound
