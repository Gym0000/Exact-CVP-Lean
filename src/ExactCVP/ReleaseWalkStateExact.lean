import ExactCVP.ReleaseWalkStateCore

/-!
# Exact residual programs

Only this specification uses suspended trees. The pending suffix starts
inside one scan, then contains zero to three whole batches and the descent
from the chosen sum. Equality here is equality of trees with both Boolean
branches, before taking any law or imposing any truth condition.
-/

namespace CVPRelease.WalkState

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open Walk (Tree Query)

variable {N P h r : ℕ} {hN : 0 < N} {x : Block N}

theorem rhs_drop (P : ℕ) {i : ℕ} (hi : i ≤ 6) :
    (targets (blocks P)).drop i = rhs P i :: (targets (blocks P)).drop (i+1) := by
  interval_cases i <;> rfl

theorem rhs_mem (P : ℕ) {i : ℕ} (hi : i ≤ 6) : rhs P i ∈ targets (blocks P) := by
  apply List.mem_of_mem_drop (i := i)
  rw [rhs_drop P hi]
  exact List.mem_cons_self

/-- Remaining whole batches, with the first success carried forward. -/
def batches (ask : ℕ → Tree P Bool) (goal : ℕ) : ℕ → Option ℕ → Tree P (Option ℕ)
  | 0, best => .leaf best
  | n+1, best => (ask goal).chain fun hit =>
      batches ask (goal+1) n (save best goal hit)

theorem save_four (m : ℕ) (a b c d : Bool) :
    save (save (save (save none (2*m) a) (2*m+1) b) (2*m+2) c) (2*m+3) d =
      Walk.select m a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem batches_four (ask : ℕ → Tree P Bool) (m : ℕ) :
    batches ask (2*m) 4 none = Walk.four ask m := by
  simp only [batches, Walk.four]
  apply congrArg (Tree.chain _)
  funext a
  apply congrArg (Tree.chain _)
  funext b
  apply congrArg (Tree.chain _)
  funext c
  apply congrArg (Tree.chain _)
  funext d
  exact congrArg Tree.leaf (save_four m a b c d)

/-- What follows the four children at level l. -/
def resume (ask : ℕ → ℕ → Tree P Bool) (l : ℕ) : Option ℕ → Tree P (Option ℕ)
  | none => .leaf none
  | some v => Walk.descend ask l v

abbrev Plan (N P : ℕ) := Tree P (Option (Coord N))

namespace State

/-- The residual search, before the final check against encoded weights. -/
def raw (s : State) (hN : 0 < N) (x : Block N) (P h r : ℕ) : Tree P (Option ℕ) :=
  let ask := Walk.target hN x P (Nat.pow 2 (h+3)) r
  let q := input hN x P (Nat.pow 2 (h+3)) r s.level s.goal
  if s.phase = .ask then
    ((Walk.scan q ((targets (blocks P)).drop s.index) s.seen).chain fun hit =>
      batches (ask s.level) (s.goal+1) (3-s.child) (save s.best s.goal hit)).chain
        (resume ask s.level)
  else .leaf s.candidate

/-- Mathematical decoding of a flat cursor, including verification. -/
def tree (s : State) (hN : 0 < N) (x : Block N) (P h r : ℕ) : Plan N P :=
  (s.raw hN x P h r).chain fun w => .leaf (verify hN x w)

theorem raw_start (hN : 0 < N) (x : Block N) (P h r l scale m : ℕ) :
    (start l scale m).raw hN x P h r =
      Walk.descend (Walk.target hN x P (Nat.pow 2 (h+3)) r) (l+1) m := by
  rw [Walk.descend, ← batches_four, batches]
  unfold raw
  dsimp only [start, ↓reduceIte]
  apply congrArg (Tree.chain _)
  funext w
  cases w <;> rfl

theorem tree_initial (hN : 0 < N) (x : Block N) (P h r : ℕ) :
    (initial h).tree hN x P h r = Walk.checked hN x P h r := by
  cases h with
  | zero => rfl
  | succ l => rw [initial, tree, raw_start]; rfl

variable {s : State}

theorem raw_close (s : State) (hN : 0 < N) (x : Block N) (P h r : ℕ)
    (hit : Bool) (w : Option ℕ) :
    (s.close hit w).raw hN x P h r =
      resume (Walk.target hN x P (Nat.pow 2 (h+3)) r) s.level w := by
  cases w with
  | none => rfl
  | some v =>
    rw [close, resume]
    split
    · next e => rw [e]; rfl
    · next e => rw [raw_start, Nat.sub_add_cancel (by omega)]

/-- A call on the next right hand side, or the exact boundary between
batches, levels, early aborts and completion. -/
theorem raw_call (hs : Valid h s) (live : s.phase = .ask) (hN : 0 < N)
    (x : Block N) (P r : ℕ) :
    s.raw hN x P h r = .call (s.query hN x P h r) (fun b => (s.step b).raw hN x P h r) := by
  unfold raw
  simp only [live, ↓reduceIte]
  rw [rhs_drop P hs.index, Walk.scan, Tree.chain, Tree.chain]
  apply congrArg (Tree.call _)
  funext b
  rw [step, ite_eq_left live]
  by_cases hi : s.index < 6
  · rw [ite_eq_left hi]
    simp only [advance, live, ↓reduceIte]
  · have last : s.index + 1 = 7 := by have := hs.index; omega
    rw [ite_eq_right hi, last, List.drop_eq_nil_of_le (by exact le_rfl),
      Walk.scan, Tree.chain]
    dsimp only
    by_cases hd : s.child < 3
    · rw [ite_eq_left hd, show 3-s.child = 3-(s.child+1)+1 by omega, batches]
      simp only [nextChild, live, ↓reduceIte]
      rfl
    · have endLevel : 3 - s.child = 0 := by omega
      rw [ite_eq_right hd, endLevel, batches, Tree.chain]
      exact (raw_close s hN x P h r _ _).symm

/-- The implementation emits exactly the call in the tree and both
continuations agree, including on a branch with probability zero. -/
theorem tree_call (hs : Valid h s) (live : s.phase = .ask) (hN : 0 < N)
    (x : Block N) (P r : ℕ) :
    s.tree hN x P h r = .call (s.query hN x P h r) (fun b => (s.step b).tree hN x P h r) := by
  rw [tree, raw_call hs live, Tree.chain]
  rfl

theorem tree_leaf (stop : s.phase ≠ .ask) (hN : 0 < N) (x : Block N) (P h r : ℕ) :
    s.tree hN x P h r = .leaf (verify hN x s.candidate) := by
  simp only [tree, raw, stop, ↓reduceIte, Tree.chain]

theorem query_valid (hs : Valid h s) (hN : 0 < N) (x : Block N) (hp : 2 ≤ P) (r : ℕ) :
    Walk.Valid (s.query hN x P h r) :=
  Walk.input_valid hN x hp (Nat.two_pow_pos _) r s.level s.goal (rhs_mem P hs.index)

end State

/-- Relation suitable for a host node invariant. Both parameters h and r
stay fixed as the represented subtree changes. -/
structure Rep (hN : 0 < N) (x : Block N) (h r : ℕ) (s : State) (t : Plan N P) : Prop where
  valid : State.Valid h s
  eq : s.tree hN x P h r = t

variable {s : State} {t : Plan N P} {q : Query P} {next : Bool → Plan N P}
  {out : Option (Coord N)}

theorem Rep.initial (hN : 0 < N) (x : Block N) (P h r : ℕ) :
    Rep hN x h r (State.initial h) (Walk.checked hN x P h r) :=
  ⟨State.valid_initial h, State.tree_initial hN x P h r⟩

/-- Exact initialization with the very same signed multiplier draw. -/
theorem signed_initial (hN : 0 < N) (A B C : Edge N)
    (r : Fin (2^(Walk.signedTrial hN A B C).bits)) :
    let x := encode A B C
    Rep hN x (height x) r.val (State.initial (height x)) ((Walk.signedTrial hN A B C).plan r) :=
  Rep.initial hN (encode A B C) _ _ r.val

theorem Rep.call (a : Rep hN x h r s (.call q next)) :
    s.phase = .ask ∧ q = s.query hN x P h r ∧ ∀ b, Rep hN x h r (s.step b) (next b) := by
  have e := a.eq
  by_cases live : s.phase = .ask
  · rw [State.tree_call a.valid live] at e
    obtain ⟨eq, ef⟩ := Tree.call.inj e
    exact ⟨live, eq.symm, fun b => ⟨a.valid.step b, congrFun ef b⟩⟩
  · rw [State.tree_leaf live] at e
    contradiction

theorem Rep.leaf (a : Rep (P := P) hN x h r s (.leaf out)) :
    s.phase ≠ .ask ∧ out = verify hN x s.candidate := by
  have e := a.eq
  by_cases live : s.phase = .ask
  · rw [State.tree_call a.valid live] at e
    contradiction
  · rw [State.tree_leaf live] at e
    exact ⟨live, (Tree.leaf.inj e).symm⟩

theorem Rep.view (a : Rep hN x h r s t) :
    (s.phase = .ask ∧ ∃ f, t = .call (s.query hN x P h r) f ∧
      ∀ b, Rep hN x h r (s.step b) (f b)) ∨
    (s.phase ≠ .ask ∧ t = .leaf (verify hN x s.candidate)) := by
  rw [← a.eq]
  by_cases live : s.phase = .ask
  · exact .inl ⟨live, _, State.tree_call a.valid live hN x P r, fun b => ⟨a.valid.step b, rfl⟩⟩
  · exact .inr ⟨live, State.tree_leaf live hN x P h r⟩

#print axioms batches
#print axioms State.tree
#print axioms State.tree_initial
#print axioms State.tree_call
#print axioms State.tree_leaf
#print axioms signed_initial
#print axioms Rep.call
#print axioms Rep.leaf
#print axioms Rep.view

end CVPRelease.WalkState
