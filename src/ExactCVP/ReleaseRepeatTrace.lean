import ExactCVP.ReleaseRepeatFinish

/-!
# A chronological record of physical calls

A visit keeps the entrance state and the supported return of the call.
These records are mathematical observations. The running loop stores only
two counters and uses one static copy of the decision guest.
-/
namespace CVPRelease.Repeat

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open RSA.RAM.Lib RSA.RAM.Lib.Compose CVPRelease.Flow Guest

structure Visit where
  input : State
  reply : Exit Bool

def Visit.bit (v : Visit) := v.reply.value
def Visit.remaining (v : Visit) := (v.input.mem 217).toNat
def Visit.count (v : Visit) := (v.input.mem 216).toNat
def Visit.elapsed (v : Visit) := v.reply.state.time - v.input.time
def Visit.ticks (v : Visit) := 2 + v.reply.ticks + 2
def Visit.cost (pc p : ℕ) (v : Visit) :=
  beforeCost pc p v.remaining + v.elapsed + updateCost v.count v.remaining v.bit

def replies (vs : List Visit) : List Bool := vs.map Visit.bit
def observed (z : Exit (List Visit)) : List Bool := replies z.value

/-- The support witness concerns the whole single-call PMF at the recorded
input state. In particular it carries the single-call resumption identity. -/
structure Visit.Valid (H G : Program) (pc F p : ℕ) (x : List Bool) (T : ℕ) (v : Visit) : Prop where
  site : v.input.pc = callPC pc
  start : BoolCall.Start F p v.input x
  supported : ∃ μ, BoolCall.Run H G F p v.input x T μ ∧ v.reply ∈ μ.support

/-- A complete traversal from the test at r+1 to the next test at r. -/
structure Round (H G : Program) (pc F p L : ℕ) (x : List Bool) (T r c : ℕ)
    (s t : State) (v : Visit) : Prop where
  ready : Ready pc G.length F p L (r+1) c s x
  pre : Before H pc F p (r+1) s v.input x
  call : Visit.Valid H G pc F p x T v
  post : Clear.Path H v.reply.state t 2 (updateCost c (r+1) v.bit) {216,217}
  next : Ready pc G.length F p L r (Vote.addVote c v.bit) t x
  same : SameOutside scratch s.mem t.mem

/-- Attach the two deterministic ticks on each side of the variable call. -/
def push (v : Visit) (z : Exit (List Visit)) : Exit (List Visit) :=
  ⟨v :: z.value, z.state, 2 + (v.reply.ticks + (2 + z.ticks))⟩

/-- A path through the one placed loop, ending just after its comparison.
The indices are the actual values of 217 and 216 at the initial test. -/
inductive Trace (H G : Program) (pc F p L : ℕ) (x : List Bool) (T : ℕ) :
    ℕ → ℕ → State → Exit (List Visit) → Prop where
  | done {s t : State} {c : ℕ} (ready : Ready pc G.length F p L 0 c s x)
      (out : Finish H pc G.length L c s t) :
      Trace H G pc F p L x T 0 c s ⟨[], t, finishTicks L c⟩
  | step {s t : State} {r c : ℕ} {v : Visit} {z : Exit (List Visit)}
      (one : Round H G pc F p L x T r c s t v)
      (rest : Trace H G pc F p L x T r (Vote.addVote c v.bit) t z) :
      Trace H G pc F p L x T (r+1) c s (push v z)

/-- Include the actual five-instruction entry in the full path. -/
def History (H G : Program) (F p L : ℕ) (s : State) (x : List Bool) (T : ℕ)
    (z : Exit (List Visit)) : Prop :=
  ∃ t w, Clear.Path H s t 5 (entryCost s.pc G.length L) {216,217,221,222} ∧
    Trace H G s.pc F p L x T L 0 t w ∧ z = Exit.after 5 w

variable {H G : Program} {pc F p L T r c : ℕ} {x : List Bool} {s t : State}
  {v : Visit} {z : Exit (List Visit)}

theorem Visit.Valid.end_of_call (h : Visit.Valid H G pc F p x T v) :
    BoolCall.End F p G.length T v.input x v.reply := by
  obtain ⟨_, cert, member⟩ := h.supported
  exact cert.valid _ member

theorem Visit.Valid.physical (h : Visit.Valid H G pc F p x T v) :
    v.reply.state ∈ (run H v.reply.ticks v.input).support := by
  obtain ⟨_, cert, member⟩ := h.supported
  exact cert.physical.physical _ member

theorem Visit.Valid.bounds (h : Visit.Valid H G pc F p x T v) :
    v.reply.ticks ≤ BoolCall.steps x.length T ∧
    v.elapsed ≤ BoolCall.time F (callPC pc) G.length x.length T := by
  obtain ⟨_, cert, member⟩ := h.supported
  have time := h.end_of_call.timeBound
  rw [h.site] at time
  exact ⟨cert.physical.bounded _ member, by unfold elapsed; omega⟩

theorem Round.counters (h : Round H G pc F p L x T r c s t v) :
    v.remaining = r+1 ∧ v.count = c := by
  have same := h.pre.path.frame
  simp only [Visit.remaining, Visit.count, same 217 (by simp), same 216 (by simp),
    h.ready.left, h.ready.count, Int.toNat_natCast, and_self]

theorem Round.clock (h : Round H G pc F p L x T r c s t v) :
    t.time = s.time + v.cost pc p := by
  obtain ⟨left, count⟩ := h.counters
  have mono := FasterSVP.RAM.run_time_mono H _ _ _ h.call.physical
  rw [Visit.cost, left, count, Visit.elapsed, h.post.time]
  have first := h.pre.path.time
  omega

theorem Round.physical (h : Round H G pc F p L x T r c s t v) :
    t ∈ (run H v.ticks s).support := by
  rw [Visit.ticks, run_add]
  refine (PMF.mem_support_bind_iff ..).mpr ⟨v.reply.state, ?_, ?_⟩
  · rw [run_add, h.pre.path.run_eq, PMF.pure_bind]
    exact h.call.physical
  · rw [h.post.run_eq, PMF.mem_support_pure_iff]

theorem Trace.length (h : Trace H G pc F p L x T r c s z) : z.value.length = r := by
  induction h with
  | done => rfl
  | step _ _ ih => exact congrArg Nat.succ ih

theorem Trace.each (h : Trace H G pc F p L x T r c s z) :
    ∀ v ∈ z.value, Visit.Valid H G pc F p x T v ∧ v.count + v.remaining ≤ L := by
  induction h with
  | done => exact fun _ hv => False.elim (List.not_mem_nil hv)
  | step one _ ih =>
    simp only [push, List.forall_mem_cons]
    refine ⟨⟨one.call, ?_⟩, ih⟩
    rw [one.counters.1, one.counters.2]
    exact one.ready.bound

/-- A checkpoint records the preceding count before the current reply.
The final counter is therefore the initial count plus the suffix tally. -/
theorem tally_step (c : ℕ) (v : Visit) (vs : List Visit) :
    c + Vote.tally (replies (v :: vs)) = Vote.addVote c v.bit + Vote.tally (replies vs) := by
  change c + Vote.tally (v.bit :: replies vs) = _
  rw [Vote.tally_cons, Vote.addVote, Vote.addVote]
  omega

theorem Trace.terminal (h : Trace H G pc F p L x T r c s z) :
    ∃ u, Ready pc G.length F p L 0 (c + Vote.tally (observed z)) u x ∧
      Finish H pc G.length L (c + Vote.tally (observed z)) u z.state ∧
      SameOutside scratch s.mem u.mem := by
  induction h with
  | done ready out => exact ⟨_, ready, out, SameOutside.refl _ _⟩
  | @step s t r c v w one _ ih =>
    obtain ⟨u, ready, out, same⟩ := ih
    change ∃ u, Ready _ _ _ _ _ _ (c + Vote.tally (replies (v :: w.value))) u _ ∧
      Finish _ _ _ _ (c + Vote.tally (replies (v :: w.value))) u w.state ∧ _
    rw [tally_step]
    exact ⟨u, ready, out, fun i hi => (same i hi).trans (one.same i hi)⟩

theorem Trace.exact (h : Trace H G pc F p L x T r c s z) :
    z.state.time = s.time + (z.value.map (Visit.cost pc p)).sum +
      finishCost pc G.length L (c + Vote.tally (observed z)) ∧
    z.ticks = (z.value.map Visit.ticks).sum + finishTicks L (c + Vote.tally (observed z)) := by
  induction h with
  | @done s t c _ out =>
    change _ = _ + 0 + finishCost _ _ _ c ∧ _ = 0 + finishTicks L c
    exact ⟨out.path.time, (Nat.zero_add _).symm⟩
  | @step s t r c v w one _ ih =>
    simp only [push, observed, List.map_cons, List.sum_cons, tally_step, Visit.ticks]
    unfold observed at ih
    have clock := one.clock
    omega

#print axioms Trace.terminal
#print axioms Trace.exact
#print axioms Round.physical

end CVPRelease.Repeat
