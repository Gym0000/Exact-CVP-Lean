import ExactCVP.ReleaseBlockABI
import ExactCVP.ReleaseAdaptive
import ExactCVP.ReleaseWalkStateConnect
import ExactCVP.ReleaseWalkStateBoundary

/-!
# Constant-word control for the signed AVW trial

* `State.initial` and `State.step` are the complete online control. A
  running cursor uses one reply per transition. At a stop the verifier
  consumes its optional candidate.
* `signed_first`, `signed_prefix` and `signed_trace_iff` relate it to
  the exact signed plan. `signed_replies` covers every string of replies,
  including strings that continue past a failed level.
* `State.At` binds 240 through 249 and 255. `Fixed` binds 210 through 215.
  The pure word readers `requested`, `dispatch` and `selected` compute
  the query, successor from 229 and output for 250 through 253.
* `Rep.request`, `Rep.returned`, `Rep.result` and `Local.connectors` give
  the local refinement and its physical interface. The deterministic
  RAM moves and the random initializer remain separate hardware tasks.
* `State.Valid.sizes` and `width_log` bound the changing words on every
  branch. `Steps.endpoints` counts calls down to the precise abort level.
-/

namespace CVPRelease.WalkState

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open Walk (Query)

variable {N P h r : ℕ} {hN : 0 < N} {x : Block N}
  {s : State} {t : Plan N P} {xs : List (Query P × Bool)}

/-- Supply a finite list of replies and retain exactly the calls that
consumed a bit. The remaining suffix can be nonempty only at a stop. -/
theorem State.consume (s : State) (hN : 0 < N) (x : Block N) (P h r : ℕ) (bs : List Bool) :
    ∃ (xs : List (Query P × Bool)) (unused : List Bool),
      bs = xs.map Prod.snd ++ unused ∧ Steps hN x P h r s xs (s.follow bs) ∧
      (unused = [] ∨ (s.follow bs).phase ≠ .ask) := by
  induction bs generalizing s with
  | nil => exact ⟨[], [], rfl, .nil _, .inl rfl⟩
  | cons b bs ih =>
    by_cases live : s.phase = .ask
    · obtain ⟨xs, rest, eq, path, term⟩ := ih (s.step b)
      exact ⟨(s.query hN x P h r, b) :: xs, rest, congrArg (List.cons b) eq,
        .cons live path, term⟩
    · rw [follow_stopped live]
      exact ⟨[], b :: bs, rfl, .nil _, .inr live⟩

/-- A deterministic flat cursor for any given prefix of calls. -/
theorem Rep.after (z : Rep hN x h r s t) {v : Plan N P} (path : TreeSteps t xs v) :
    let u := s.follow (xs.map Prod.snd)
    Steps hN x P h r s xs u ∧ Rep hN x h r u v ∧ xs.length + u.slots = s.slots := by
  obtain ⟨u, p, rep⟩ := z.prefix_iff.mp path
  dsimp only
  rw [p.follow]
  exact ⟨p, rep, (p.account z.valid).2⟩

section Signed

variable (hN : 0 < N) (A B C : Edge N)
  (draw : Adaptive.Multiplier (Walk.signedTrial hN A B C).bits)

/-- The signed height is positive. Its first query has old sum, child,
target and right hand side all zero and shift divisor 2^(h-1). -/
theorem signed_first :
    let x := encode A B C
    let h := height x
    let P := padSize N h
    State.initial h = State.start (h-1) (2^(h-1)) 0 ∧
    (Walk.signedTrial hN A B C).plan draw =
      .call (input hN x P (2^(h+3)) draw.val (h-1) 0 0)
        (fun b => ((State.initial h).step b).tree hN x P h draw.val) := by
  intro x h P
  refine ⟨rfl, ?_⟩
  exact (signed_initial hN A B C draw).eq.symm.trans
    (State.tree_call (State.valid_initial h) rfl hN x P draw.val)

/-- The signed prefix theorem starts with an observation of the original
plan. Its cursor is determined by just the ordered bits in that prefix.
The depth charge and the multiplier and cursor widths hold at this node. -/
theorem signed_prefix
    {xs : List (Query (padSize N (height (encode A B C))) × Bool)}
    {t : Plan N (padSize N (height (encode A B C)))}
    (path : TreeSteps ((Walk.signedTrial hN A B C).plan draw) xs t) :
    let x := encode A B C
    let h := height x
    let P := padSize N h
    let s := (State.initial h).follow (xs.map Prod.snd)
    Steps hN x P h draw.val (State.initial h) xs s ∧ Rep hN x h draw.val s t ∧
      xs.length + s.slots = 28*h ∧ State.Sizes h P s ∧ draw.val.size ≤ width h P := by
  intro x h P s
  obtain ⟨steps, rep, eq⟩ := (signed_initial hN A B C draw).after path
  exact ⟨steps, rep, eq.trans (State.slots_initial h), rep.valid.sizes (padSize_spec N h).2.1,
    multiplier_bits (draw.isLt.trans_eq (Walk.multiplier_count N h))⟩

/-- In the other direction, even a wholly arbitrary string of replies
determines a genuine prefix of the original signed plan. On exhaustion
of the depth budget the transcript is necessarily complete. -/
theorem signed_replies (bs : List Bool) :
    let x := encode A B C
    let h := height x
    let P := padSize N h
    let t := (Walk.signedTrial hN A B C).plan draw
    let s := (State.initial h).follow bs
    ∃ (xs : List (Query P × Bool)) (unused : List Bool),
      bs = xs.map Prod.snd ++ unused ∧ (unused = [] ∨ s.phase ≠ .ask) ∧
      Steps hN x P h draw.val (State.initial h) xs s ∧
      TreeSteps t xs (s.tree hN x P h draw.val) ∧
      xs.length + s.slots = 28*h ∧ State.Sizes h P s ∧
      (28*h ≤ bs.length → t.Trace xs (verify hN x s.candidate)) := by
  intro x h P t s
  obtain ⟨xs, unused, eq, p, term⟩ := (State.initial h).consume hN x P h draw.val bs
  have z := signed_initial hN A B C draw
  obtain ⟨valid, count⟩ := p.account z.valid
  refine ⟨xs, unused, eq, term, p, p.tree z, count.trans (State.slots_initial h),
    valid.sizes (padSize_spec N h).2.1, ?_⟩
  intro enough
  exact z.trace_iff.mpr ⟨s, p, State.done_by enough, rfl⟩

/-- No extra completed transcripts and none lost. In particular, a
negative answer to a repeated query may follow a positive answer. -/
theorem signed_trace_iff
    (xs : List (Query (padSize N (height (encode A B C))) × Bool)) (out : Option (Coord N)) :
    let x := encode A B C
    let h := height x
    let P := padSize N h
    let s := (State.initial h).follow (xs.map Prod.snd)
    ((Walk.signedTrial hN A B C).plan draw).Trace xs out ↔
      Steps hN x P h draw.val (State.initial h) xs s ∧
        s.phase ≠ .ask ∧ out = verify hN x s.candidate := by
  intro x h P s
  rw [(signed_initial hN A B C draw).trace_iff]
  constructor
  · rintro ⟨u, path, stop, eq⟩
    have same : s = u := path.follow
    rw [same]
    exact ⟨path, stop, eq⟩
  · exact fun e => ⟨s, e⟩

end Signed

#print axioms State.initial
#print axioms State.step
#print axioms State.query
#print axioms State.output
#print axioms State.read
#print axioms requested
#print axioms dispatch
#print axioms selected
#print axioms signed_first
#print axioms signed_initial
#print axioms signed_prefix
#print axioms signed_replies
#print axioms signed_trace_iff
#print axioms Rep.view
#print axioms Rep.request
#print axioms Rep.returned
#print axioms Rep.result
#print axioms State.Valid.sizes
#print axioms State.At.bits_le
#print axioms signed_connectors

end CVPRelease.WalkState
