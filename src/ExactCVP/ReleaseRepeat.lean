import ExactCVP.ReleaseBoolCall
import ExactCVP.ReleaseRepeatCheckpoint
import ExactCVP.ReleaseRepeatExample

/-!
# A fixed, returning majority loop for a decision guest

Place `code pc G` at any absolute host PC. Register 218 supplies L, 219
points at the input header and 220 supplies the clean bank boundary.
Register 216 returns the count and 229 returns the strict majority bit.
Register 217 ends at zero. The source, 218, 219 and 220 are preserved.

* `repeat_call` gives the returning `Run` contract, including both laws.
* `physical` exposes the segment, exact bill and every physical checkpoint.
* `record` gives the joint visit law. `Recorded.product` and
  `Recorded.checkpoint_mass` identify ordered histories and prefix counts.
* `embedded` gives the continuation equation and actual next instruction.
* `boosted` and `triangle` give the physical amplified error guarantees.
* `zero`, `End.tie`, `Run.one`, `Run.two` and `Example.two_coin` cover the
  empty, tied, single and paired cases, including a placed random guest.
-/
namespace CVPRelease.Repeat

open LinftySVP.Algorithm Guest CVPRelease.Flow

variable {H G : Program} {F p L T : ℕ} {s : State} {x : List Bool}
    {total correct : Memory → Prop} {μ : PMF (Exit Bool)}

/-- A pathwise bound with the cost of exactly L single-call allowances.
The zero-call case has the separate exact execution theorem `zero`. -/
theorem Run.time_linear (h : Run H G F p L s x T μ) (pos : 0 < L) {y : Exit Bool}
    (hy : y ∈ μ.support) :
    y.state.time ≤ s.time + L * (BoolCall.time F (callPC s.pc) G.length x.length T +
      246 + 9 * Nat.log 2 L + 4 * addressBits (endPC s.pc G.length) + addressBits p) :=
  (h.valid y hy).timeBound.trans (Nat.add_le_add_left (Repeat.time_linear _ _ _ _ _ _ _ pos) _)

/-- Both observable registers, pathwise resources and the witness for every
visit are coupled to the same physical exits of a single host program. -/
theorem physical (pl : Placed H s.pc (code s.pc G)) (st : Start F p L s x)
    (spec : Spec.Trial G x T total correct) :
    ∃ μ : PMF (Exit Bool), Segment H s (steps x.length T L) μ ∧
      μ.map Exit.value = Vote.repeated G x T L ∧
      μ.map Verdict.registerBit = Vote.repeated G x T L ∧
      μ.map readCount = Vote.counts (Vote.trialBit G x T) L ∧
      ∀ y ∈ μ.support, End G F p L T s x y ∧
        ∃ vs : List Visit, vs.length = L ∧ readCount y = Vote.tally (replies vs) ∧
          y.state.time = s.time + bill s.pc G.length p L vs ∧ y.ticks = tickBill L vs ∧
          History H G F p L s x T ⟨vs,y.state,y.ticks⟩ ∧
          ∀ i ≤ L, ∃ u, Checkpoint H G F p L s x T ⟨vs,y.state,y.ticks⟩ i u := by
  obtain ⟨μ, h⟩ := repeat_call pl st spec
  refine ⟨μ, h.physical, h.law, h.answer, h.counts, ?_⟩
  intro y hy
  obtain ⟨vs, hist, len, count, clock, ticks⟩ := h.history hy
  exact ⟨h.valid y hy, vs, len, count, clock, ticks, hist, fun _ hi => hist.checkpoint hi⟩

/-- The suffix is unrestricted, including an empty suffix. The residual
fuel is computed separately for each realized number of machine ticks. -/
theorem embedded (before G after : Program) (pc : s.pc = before.length)
    (st : Start F p L s x) (spec : Spec.Trial G x T total correct) :
    let host := before ++ code before.length G ++ after
    ∃ μ, Run host G F p L s x T μ ∧
      (∀ y ∈ μ.support, host[y.state.pc]? = after[0]?) ∧
      ∀ N ≥ steps x.length T L, run host N s =
        μ.bind (fun y => run host (N-y.ticks) y.state) := by
  intro host
  have pl : Placed host s.pc (code s.pc G) := by
    rw [pc]
    exact placed_code before G after
  obtain ⟨ν, h⟩ := repeat_call pl st spec
  refine ⟨ν, h, ?_, h.physical.resume⟩
  intro y hy
  rw [(h.valid y hy).next, pc, ← List.length_append]
  unfold host
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]

#print axioms setup
#print axioms reload
#print axioms update
#print axioms compareVotes
#print axioms reject
#print axioms code
#print axioms size
#print axioms fragments
#print axioms record
#print axioms repeat_call
#print axioms physical
#print axioms embedded
#print axioms Run.time_linear
#print axioms Run.joint
#print axioms Run.mass
#print axioms Recorded.product
#print axioms Recorded.checkpoint_mass
#print axioms Checkpoint.visit
#print axioms boosted
#print axioms triangle
#print axioms zero
#print axioms End.tie
#print axioms Example.two_coin

end CVPRelease.Repeat
