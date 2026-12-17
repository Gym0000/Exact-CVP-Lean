import ExactCVP.ReleaseWalkStateExact

/-!
# Counting and matching arbitrary histories

A slot is a position in the full schedule of 28 calls per level. An abort
leaves all the lower levels unused. Counting these skipped slots gives an
exact conservation law, including at the final transition.
-/

namespace CVPRelease.WalkState

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open Walk (Tree Query)

variable {N P h r : ℕ} {hN : 0 < N} {x : Block N} {s u : State}

namespace State

/-- Number of positions left in the schedule, including skipped levels. -/
def slots (s : State) : ℕ :=
  match s.phase with
  | .ask => 28*s.level + (28 - (7*s.child + s.index))
  | .abort => 28*s.level
  | .finish => 0

theorem slots_initial (h : ℕ) : (initial h).slots = 28*h := by
  cases h with
  | zero => rfl
  | succ l => simp [initial, start, slots, Nat.mul_succ]

theorem Valid.slots_pos (hs : Valid h s) (live : s.phase = .ask) : 0 < s.slots := by
  have := hs.index
  have := hs.child
  simp only [slots, live]
  omega

theorem Valid.slots_le (hs : Valid h s) : s.slots ≤ 28*h := by
  have := hs.level
  cases hp : s.phase with
  | ask =>
    have := hs.active hp
    simp only [slots, hp]
    omega
  | abort => simp only [slots, hp]; omega
  | finish => exact (show s.slots = 0 by simp [slots, hp]).le.trans (Nat.zero_le _)

theorem slots_close (s : State) (hit : Bool) (w : Option ℕ) :
    (s.close hit w).slots = 28*s.level := by
  cases w with
  | none => rfl
  | some v =>
    rw [close]
    split
    · next hz => simp [slots, hz]
    · next hn =>
      simp only [slots, start, Nat.mul_zero, Nat.add_zero, Nat.sub_zero]
      omega

/-- Exactly one call is charged, even at a boundary. -/
theorem Valid.slots_step (hs : Valid h s) (live : s.phase = .ask) (b : Bool) :
    (s.step b).slots + 1 = s.slots := by
  have := hs.index
  have := hs.child
  rw [State.step, ite_eq_left live]
  split
  · simp only [State.advance, slots, live]
    omega
  · dsimp only
    split
    · simp only [State.nextChild, slots, live]
      omega
    · rw [slots_close]
      simp only [slots, live]
      omega

/-- Test driver for a finite string of replies. Extra bits after a stop
are ignored. The online implementation needs only `step`. -/
def follow (s : State) (bs : List Bool) := bs.foldl step s

theorem follow_append (s : State) (bs cs : List Bool) :
    s.follow (bs ++ cs) = (s.follow bs).follow cs := List.foldl_append

theorem follow_stopped (stop : s.phase ≠ .ask) (bs : List Bool) : s.follow bs = s := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (s.step b).follow bs = s
    rw [stopped stop, ih]

theorem Valid.follow (hs : Valid h s) (bs : List Bool) : Valid h (s.follow bs) := by
  induction bs generalizing s with
  | nil => exact hs
  | cons b bs ih => exact ih (hs.step b)

theorem Valid.follow_done (hs : Valid h s) {bs : List Bool} (enough : s.slots ≤ bs.length) :
    (s.follow bs).phase ≠ .ask := by
  induction bs generalizing s with
  | nil =>
    intro live
    exact Nat.not_le_of_lt (hs.slots_pos live) enough
  | cons b bs ih =>
    by_cases live : s.phase = .ask
    · apply ih (hs.step b)
      rw [List.length_cons, ← hs.slots_step live b] at enough
      exact Nat.le_of_succ_le_succ enough
    · rw [follow_stopped live]
      exact live

theorem done_by {bs : List Bool} (enough : 28*h ≤ bs.length) :
    ((initial h).follow bs).phase ≠ .ask :=
  (valid_initial h).follow_done (by rw [slots_initial]; exact enough)

end State

/-- A prefix of the tree with the exact ordered calls and replies. -/
inductive TreeSteps : Plan N P → List (Query P × Bool) → Plan N P → Prop where
  | nil (t : Plan N P) : TreeSteps t [] t
  | cons {q : Query P} {f : Bool → Plan N P} {b : Bool} {xs : List (Query P × Bool)}
      {v : Plan N P} (tail : TreeSteps (f b) xs v) :
      TreeSteps (.call q f) ((q,b) :: xs) v

/-- The same observation on the flat state machine. There is no transition
out of a stopped state, even if more bits are available. -/
inductive Steps (hN : 0 < N) (x : Block N) (P h r : ℕ) :
    State → List (Query P × Bool) → State → Prop where
  | nil (s : State) : Steps hN x P h r s [] s
  | cons {s u : State} {b : Bool} {xs : List (Query P × Bool)}
      (live : s.phase = .ask) (tail : Steps hN x P h r (s.step b) xs u) :
      Steps hN x P h r s ((s.query hN x P h r,b) :: xs) u

variable {xs : List (Query P × Bool)} {t v : Plan N P} {out : Option (Coord N)}

theorem Steps.follow (p : Steps hN x P h r s xs u) : s.follow (xs.map Prod.snd) = u := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem Steps.account (p : Steps hN x P h r s xs u) (hs : State.Valid h s) :
    State.Valid h u ∧ xs.length + u.slots = s.slots := by
  induction p with
  | nil => exact ⟨hs, Nat.zero_add _⟩
  | @cons s u b xs live _ ih =>
    obtain ⟨hu, eq⟩ := ih (hs.step b)
    refine ⟨hu, ?_⟩
    rw [List.length_cons, Nat.succ_add, eq]
    exact hs.slots_step live b

theorem Steps.tree (p : Steps hN x P h r s xs u) (a : Rep hN x h r s t) :
    TreeSteps t xs (u.tree hN x P h r) := by
  induction p generalizing t with
  | nil => rw [a.eq]; exact .nil _
  | cons live _ ih =>
    rw [← a.eq, State.tree_call a.valid live]
    exact .cons (ih ⟨a.valid.step _, rfl⟩)

/-- Both directions hold for partial histories, even inside a batch. -/
theorem Rep.prefix_iff (a : Rep hN x h r s t) :
    TreeSteps t xs v ↔ ∃ u, Steps hN x P h r s xs u ∧ Rep hN x h r u v := by
  constructor
  · intro p
    induction p generalizing s with
    | nil => exact ⟨_, .nil _, a⟩
    | @cons q f b xs v _ ih =>
      obtain ⟨live, rfl, next⟩ := a.call
      obtain ⟨u, path, rep⟩ := ih (next b)
      exact ⟨u, .cons live path, rep⟩
  · rintro ⟨u, p, z⟩
    rw [← z.eq]
    exact p.tree a

theorem trace_iff_prefix :
    t.Trace xs out ↔ TreeSteps t xs (.leaf out) := by
  constructor
  · intro p
    induction p with
    | leaf => exact .nil _
    | call _ ih => exact .cons ih
  · intro p
    generalize eq : (Tree.leaf out : Plan N P) = v at p
    induction p with
    | nil => subst_vars; exact .leaf _
    | cons _ ih => exact .call (ih eq)

/-- Equality of the full transcript relations, including every abort. -/
theorem Rep.trace_iff (a : Rep hN x h r s t) :
    t.Trace xs out ↔ ∃ u, Steps hN x P h r s xs u ∧ u.phase ≠ .ask ∧
      out = verify hN x u.candidate := by
  rw [trace_iff_prefix, a.prefix_iff]
  constructor
  · rintro ⟨u, p, z⟩
    exact ⟨u, p, z.leaf⟩
  · rintro ⟨u, p, stop, rfl⟩
    exact ⟨u, p, (p.account a.valid).1, State.tree_leaf stop hN x P h r⟩

/-- At an abort all lower levels are unvisited. Every candidate, accepted
or rejected by verification, has used the full schedule. -/
theorem Steps.endpoints (p : Steps hN x P h r (State.initial h) xs u)
    (stop : u.phase ≠ .ask) :
    (u.phase = .abort ∧ u.candidate = none ∧ xs.length = 28*(h-u.level)) ∨
    (u.phase = .finish ∧ u.level = 0 ∧ u.candidate ≠ none ∧ xs.length = 28*h) := by
  obtain ⟨hu, count⟩ := p.account (State.valid_initial h)
  rw [State.slots_initial] at count
  cases e : u.phase with
  | ask => contradiction
  | abort =>
    simp only [State.slots, e] at count
    refine .inl ⟨rfl, by simp [State.candidate, e], ?_⟩
    rw [Nat.mul_sub]
    omega
  | finish =>
    simp only [State.slots, e, Nat.add_zero] at count
    exact .inr ⟨rfl, (hu.finish e).1, by simpa [State.candidate, e] using (hu.finish e).2, count⟩

#print axioms State.slots
#print axioms State.follow
#print axioms State.done_by
#print axioms Rep.prefix_iff
#print axioms Rep.trace_iff
#print axioms Steps.endpoints

end CVPRelease.WalkState
