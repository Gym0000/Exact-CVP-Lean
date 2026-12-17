import ExactCVP.ReleaseRepeatRun

/-!
# Cutting a recorded physical path at an arbitrary test

The same list determines the running true count, the exact prefix clock,
and the split of the realized ticks. Both halves have physical support.
The suffix retains the original final state, even if a caller instruction
would modify that state on the very next tick.
-/
namespace CVPRelease.Repeat

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured CVPRelease.Flow

variable {H G : Program} {pc F p L T r c i : ℕ} {x : List Bool} {s t : State}
    {z : Exit (List Visit)}

theorem Trace.ready (h : Trace H G pc F p L x T r c s z) :
    Ready pc G.length F p L r c s x := by
  cases h with
  | done ready _ => exact ready
  | step one _ => exact one.ready

theorem Trace.physical (h : Trace H G pc F p L x T r c s z) :
    z.state ∈ (run H z.ticks s).support := by
  induction h with
  | done _ out =>
    simp only [out.path.run_eq, PMF.mem_support_pure_iff]
  | @step s t r c v w one _ ih =>
    have ticks : (push v w).ticks = v.ticks + w.ticks := by
      simp only [push, Visit.ticks, Nat.add_assoc]
    rw [ticks, run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨t, one.physical, ih⟩

theorem Trace.cut (h : Trace H G pc F p L x T r c s z) (hi : i ≤ r) :
    ∃ u w, Trace H G pc F p L x T (r-i) (c + Vote.tally (replies (z.value.take i))) u w ∧
      w.value = z.value.drop i ∧ w.state = z.state ∧
      z.ticks = ((z.value.take i).map Visit.ticks).sum + w.ticks ∧
      u ∈ (run H ((z.value.take i).map Visit.ticks).sum s).support ∧
      u.time = s.time + ((z.value.take i).map (Visit.cost pc p)).sum ∧
      SameOutside scratch s.mem u.mem := by
  induction i generalizing r c s z with
  | zero =>
    exact ⟨s, z, h, rfl, rfl, (Nat.zero_add _).symm,
      (PMF.mem_support_pure_iff ..).mpr rfl, rfl, SameOutside.refl _ _⟩
  | succ i ih =>
    cases h with
    | done => omega
    | @step a b r c v w one rest =>
      obtain ⟨u, tail, trace, vals, endState, ticks, reached, clock, same⟩ :=
        ih rest (Nat.le_of_succ_le_succ hi)
      simp only [push, Nat.succ_sub_succ_eq_sub, List.take_succ_cons, List.drop_succ_cons,
        List.map_cons, List.sum_cons, tally_step]
      refine ⟨u, tail, trace, vals, endState, ?_, ?_, ?_, one.same.trans same⟩
      · rw [show v.ticks = 2 + v.reply.ticks + 2 from rfl]
        omega
      · rw [run_add]
        exact (PMF.mem_support_bind_iff ..).mpr ⟨b, one.physical, reached⟩
      · rw [clock, one.clock, Nat.add_assoc]

/-- A checkpoint occurs just before the conditional transfer at the end
of the loop body. It includes the initial jump when i is zero. -/
def checkpointTicks (vs : List Visit) (i : ℕ) :=
  5 + ((vs.take i).map Visit.ticks).sum

def checkpointCost (pc n p L : ℕ) (vs : List Visit) (i : ℕ) :=
  entryCost pc n L + ((vs.take i).map (Visit.cost pc p)).sum

structure Checkpoint (H G : Program) (F p L : ℕ) (s : State) (x : List Bool)
    (T : ℕ) (z : Exit (List Visit)) (i : ℕ) (u : State) : Prop where
  ready : Ready s.pc G.length F p L (L-i) (Vote.tally (replies (z.value.take i))) u x
  same : SameOutside scratch s.mem u.mem
  clock : u.time = s.time + checkpointCost s.pc G.length p L z.value i
  reached : u ∈ (run H (checkpointTicks z.value i) s).support
  ticks : checkpointTicks z.value i ≤ z.ticks
  rest : Trace H G s.pc F p L x T (L-i) (Vote.tally (replies (z.value.take i))) u
    ⟨z.value.drop i, z.state, z.ticks - checkpointTicks z.value i⟩

theorem History.checkpoint (h : History H G F p L s x T z) (hi : i ≤ L) :
    ∃ u, Checkpoint H G F p L s x T z i u := by
  obtain ⟨t, w, first, tr, rfl⟩ := h
  obtain ⟨u, tail, trace, vals, endState, ticks, reached, clock, same⟩ := tr.cut hi
  rw [Nat.zero_add] at trace
  refine ⟨u, trace.ready, (first.frame.mono ?_).trans same, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp at hj
    rw [mem_scratch]
    omega
  · simp only [clock, first.time, checkpointCost, Exit.after, Nat.add_assoc]
  · rw [checkpointTicks, run_add, first.run_eq, PMF.pure_bind]
    exact reached
  · simp only [Exit.after, checkpointTicks]
    omega
  · simp only [Exit.after, checkpointTicks]
    rw [show 5 + w.ticks - (5 + ((w.value.take i).map Visit.ticks).sum) = tail.ticks by omega,
      ← vals, ← endState]
    exact trace

theorem Checkpoint.resume (h : Checkpoint H G F p L s x T z i t) :
    z.state ∈ (run H (z.ticks - checkpointTicks z.value i) t).support :=
  h.rest.physical

/-- At every positive test, the next record is exactly the call that
starts after the two guard and copy instructions. -/
theorem Checkpoint.visit (h : Checkpoint H G F p L s x T z i t) (lt : i < L) :
    ∃ v u, z.value[i]? = some v ∧
      Round H G s.pc F p L x T (L-i-1) (Vote.tally (replies (z.value.take i))) t u v ∧
      v.input ∈ (run H (checkpointTicks z.value i + 2) s).support ∧
      SameOutside scratch s.mem v.input.mem ∧ SameOutside scratch s.mem v.reply.state.mem := by
  have front {r c : ℕ} {w : Exit (List Visit)}
      (tr : Trace H G s.pc F p L x T (r+1) c t w) :
      ∃ v u, w.value[0]? = some v ∧ Round H G s.pc F p L x T r c t u v := by
    cases tr with
    | step one _ => exact ⟨_, _, rfl, one⟩
  have tr := h.rest
  rw [show L-i = L-i-1+1 by omega] at tr
  obtain ⟨v, u, found, one⟩ := front tr
  have before := h.same.trans (one.pre.path.frame.mono (by simp))
  refine ⟨v, u, ?_, one, ?_, before, before.trans ?_⟩
  · simpa only [List.getElem?_drop, Nat.add_zero] using found
  · rw [run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨t, h.reached, by
      rw [one.pre.path.run_eq, PMF.mem_support_pure_iff]⟩
  · exact (call_frame one.pre.start one.call.end_of_call).mono Finset.subset_union_right

theorem draws_take (q : PMF Bool) (hi : i ≤ L) :
    (Vote.draws q L).map (List.take i) = Vote.draws q i := by
  induction i generalizing L with
  | zero => exact PMF.map_const _ _
  | succ i ih =>
    cases L with
    | zero => omega
    | succ L =>
      rw [Vote.draws, Vote.draws, PMF.map_bind]
      apply Flow.bind_on
      intro b _
      rw [PMF.map_comp, ← ih (Nat.le_of_succ_le_succ hi), PMF.map_comp]
      rfl

/-- Marginal of the actual counter at any checkpoint, measured on the
joint law of complete paths. The identifying event retains the supported
prefix and suffix, the frame, and the exact clock at that test. -/
theorem Recorded.checkpoint_mass {μ : PMF (Exit (List Visit))} (h : Recorded H G F p L s x T μ)
    (hi : i ≤ L) (c : ℕ) :
    μ.toOuterMeasure {z | ∃ u, Checkpoint H G F p L s x T z i u ∧ u.mem 216 = c} =
      Vote.counts (Vote.trialBit G x T) i c := by
  have law := Vote.counts_eq_draws (Vote.trialBit G x T) id i
  simp only [PMF.map_id, List.map_id] at law
  rw [law, ← draws_take (Vote.trialBit G x T) hi, ← h.law, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext z
  change ((∃ u, Checkpoint H G F p L s x T z i u ∧ u.mem 216 = c) ∧ z ∈ μ.support) ↔
    (Vote.tally ((observed z).take i) = c ∧ z ∈ μ.support)
  rw [observed, replies, ← List.map_take]
  constructor
  · rintro ⟨⟨u, cut, count⟩, hz⟩
    exact ⟨Int.ofNat_injective (cut.ready.count.symm.trans count), hz⟩
  · rintro ⟨count, hz⟩
    obtain ⟨u, cut⟩ := (h.valid z hz).checkpoint hi
    exact ⟨⟨u, cut, cut.ready.count.trans (congrArg Nat.cast count)⟩, hz⟩

#print axioms History.checkpoint
#print axioms Checkpoint.visit
#print axioms Checkpoint.resume
#print axioms Recorded.checkpoint_mass

end CVPRelease.Repeat
