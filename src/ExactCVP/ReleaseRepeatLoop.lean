import ExactCVP.ReleaseRepeatTrace

/-!
# The law of the live physical loop

At each supported return, the next call is made from its actual successor
state. The law of that suffix is proved for every valid state. Binding it
to the current call gives the product law for the observed bits, without
any independence premise on the intermediate machine states.
-/
namespace CVPRelease.Repeat

open LinftySVP.Algorithm Guest CVPRelease.Flow

def loopTicks (l T r : ℕ) := r * (BoolCall.steps l T + 4) + 6
def steps (l T L : ℕ) := 5 + loopTicks l T L

theorem loopTicks_succ (l T r : ℕ) :
    loopTicks l T (r+1) = 2 + (BoolCall.steps l T + (2 + loopTicks l T r)) := by
  rw [loopTicks, loopTicks, Nat.succ_mul]
  omega

structure LoopRun (H G : Program) (pc F p L : ℕ) (x : List Bool) (T r c : ℕ)
    (s : State) (μ : PMF (Exit (List Visit))) : Prop where
  physical : Segment H s (loopTicks x.length T r) μ
  law : μ.map observed = Vote.draws (Vote.trialBit G x T) r
  valid : ∀ z ∈ μ.support, Trace H G pc F p L x T r c s z

/-- Joint segment of visits and physical returns, starting before setup. -/
structure Recorded (H G : Program) (F p L : ℕ) (s : State) (x : List Bool) (T : ℕ)
    (μ : PMF (Exit (List Visit))) : Prop where
  physical : Segment H s (steps x.length T L) μ
  law : μ.map observed = Vote.draws (Vote.trialBit G x T) L
  valid : ∀ z ∈ μ.support, History H G F p L s x T z

variable {H G : Program} {pc F p L T r c : ℕ} {x : List Bool} {s t u : State}
  {total correct : Memory → Prop} {μ : PMF (Exit (List Visit))} {q : PMF (Exit Bool)}
  {y : Exit Bool}

theorem empty_loop (pl : Layout H G pc) (h : Ready pc G.length F p L 0 c s x) (T : ℕ) :
    ∃ μ, LoopRun H G pc F p L x T 0 c s μ := by
  obtain ⟨t, out⟩ := finish pl h
  let z : Exit (List Visit) := ⟨[], t, finishTicks L c⟩
  refine ⟨PMF.pure z, ?_, ?_, ?_⟩
  · have seg := (at_entry H t ([] : List Visit)).prepend out.path.run_eq
    rw [PMF.pure_map] at seg
    exact seg.weaken (by simpa [loopTicks] using finishTicks_le L c)
  · rw [PMF.pure_map, Vote.draws]
    rfl
  · intro w hw
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hw
    exact Trace.done h out

/-- All the suffix obligations at one supported return. The first two
ticks update the counters. The earlier test, copy and call ticks are
reattached only when certifying the entire trace. -/
structure Continuation (H G : Program) (pc F p L : ℕ) (x : List Bool) (T r c : ℕ)
    (s : State) (y : Exit Bool) (ν : PMF (Exit (List Visit))) : Prop where
  physical : Segment H y.state (2 + loopTicks x.length T r) ν
  law : ν.map observed = (Vote.draws (Vote.trialBit G x T) r).map (y.value :: ·)
  valid : ∀ w ∈ ν.support, Trace H G pc F p L x T (r+1) c s
    (Exit.after 2 (Exit.after y.ticks w))

theorem continue_round (one : Round H G pc F p L x T r c s t ⟨u,y⟩)
    (rest : LoopRun H G pc F p L x T r (Vote.addVote c y.value) t μ) :
    ∃ ν, Continuation H G pc F p L x T r c s y ν := by
  let add : List Visit → List Visit := (Visit.mk u y :: ·)
  have seg := (rest.physical.map add).prepend one.post.run_eq
  refine ⟨_, seg, ?_, ?_⟩
  · rw [PMF.map_comp, PMF.map_comp, ← rest.law, PMF.map_comp]
    rfl
  · intro w hw
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
    exact Trace.step one (rest.valid z hz)

/-- Bind the state-dependent suffixes and push the resulting joint law
forward to the chronological list of Boolean replies. -/
theorem join_round (pre : Before H pc F p (r+1) s u x)
    (call : BoolCall.Run H G F p u x T q)
    {ν : Exit Bool → PMF (Exit (List Visit))}
    (next : ∀ y ∈ q.support, Continuation H G pc F p L x T r c s y (ν y)) :
    LoopRun H G pc F p L x T (r+1) c s ((Flow.sequence q ν).map (Exit.after 2)) := by
  constructor
  · rw [loopTicks_succ]
    exact (call.physical.seq (fun y hy => (next y hy).physical)).prepend pre.path.run_eq
  · rw [PMF.map_comp, Flow.sequence, PMF.map_bind, Vote.draws, ← call.law, PMF.bind_map]
    apply Flow.bind_on
    intro y hy
    rw [PMF.map_comp, call.law]
    exact (next y hy).law
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨y, hy, hw⟩ := (PMF.mem_support_bind_iff ..).mp hw
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
    exact (next y hy).valid a ha

/-- The induction is on remaining calls. The placement and the actual
host program are fixed throughout the induction. -/
theorem loop (pl : Layout H G pc) (h : Ready pc G.length F p L r c s x)
    (spec : Spec.Trial G x T total correct) :
    ∃ μ, LoopRun H G pc F p L x T r c s μ := by
  classical
  induction r generalizing c s with
  | zero => exact empty_loop pl h T
  | succ r ih =>
    obtain ⟨u, pre⟩ := prepare pl h
    have placed : Placed H u.pc (BoolCall.code u.pc G) := by
      rw [pre.pc_eq]
      exact pl.guestAt
    obtain ⟨q, call⟩ := BoolCall.call placed pre.start spec
    have cont (y : Exit Bool) : ∃ ν, y ∈ q.support →
        Continuation H G pc F p L x T r c s y ν := by
      by_cases hy : y ∈ q.support
      · obtain ⟨t, path, ready, same⟩ := advance pl h pre (call.valid y hy)
        obtain ⟨μ, tail⟩ := ih ready
        have one : Round H G pc F p L x T r c s t ⟨u,y⟩ :=
          ⟨h, pre, ⟨pre.pc_eq, pre.start, q, call, hy⟩, path, ready, same⟩
        obtain ⟨ν, ok⟩ := continue_round one tail
        exact ⟨ν, fun _ => ok⟩
      · exact ⟨PMF.pure ⟨[], y.state, 0⟩, fun member => False.elim (hy member)⟩
    choose ν good using cont
    exact ⟨_, join_round pre call good⟩

/-- The joint law includes exact exit ticks even when the guest has
different running times on different random branches. -/
theorem record (pl : Placed H s.pc (code s.pc G)) (st : Start F p L s x)
    (spec : Spec.Trial G x T total correct) :
    ∃ μ, Recorded H G F p L s x T μ := by
  have loc := layout pl
  obtain ⟨t, first, ready⟩ := enter loc st
  obtain ⟨μ, rest⟩ := loop loc ready spec
  refine ⟨_, rest.physical.prepend first.run_eq, ?_, ?_⟩
  · rw [PMF.map_comp]
    exact rest.law
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact ⟨t, w, first, rest.valid w hw, rfl⟩

/-- The exact likelihood of each ordered answer history, without
identifying the physical return states that gave those answers. -/
theorem Recorded.product (h : Recorded H G F p L s x T μ) (bs : List Bool)
    (len : bs.length = L) :
    μ.map observed bs = (bs.map (Vote.trialBit G x T)).prod := by
  rw [h.law, ← len, Vote.draws_mass]

#print axioms loop
#print axioms record
#print axioms Recorded.product

end CVPRelease.Repeat
