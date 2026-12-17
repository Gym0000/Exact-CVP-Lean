import ExactCVP.ReleaseVoteRateFinite

/-!
# The finite price at an arbitrary physical placement

The state reached by the fixed entry text is the input of the majority
loop. The full segment includes the actual entry ticks in each exit.
The continuation may inspect the majority register immediately on return.
-/

namespace CVPRelease.VoteRate

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open VoteEnter (window enter cost writes capacity)
open CVPRelease.Flow

variable {H Z : Program} {s : State} {N P base dst h r p F : ℕ} {hN : 0 < N}
  {x : Block N} {c : WalkState.State} {total correct : Memory → Prop}

/-- On every legal wire the smaller, content-dependent guest charge
fits the same finite clock and fuel estimate. -/
theorem wire_bound (Z : Program) (T : ℕ → ℕ) (h pc : ℕ) {q : Walk.Query P}
    (legal : Walk.Valid q) (room : p + capacity P ≤ F) :
    let u := inputSize h (addressBits F) (addressBits pc) Z.length (addressBits (T P)) P.size
    let g := Adaptive.callCharge Z T (Signed.precision h) F p pc q
    let B := coefficient u * (P^2 + T P)
    g.ticks + cost q ≤ B ∧
      g.time + (window h P p).unit pc * cost q ≤ B := by
  have guest := VoteEnter.call_fits legal Z T (Signed.precision h) F p pc
  have entry := VoteEnter.cost_le legal
  obtain ⟨time, fuel⟩ := finite_bound Z T h pc legal.1 room
  exact ⟨(Nat.add_le_add guest.1 entry).trans fuel,
    (Nat.add_le_add guest.2 (Nat.mul_le_mul_left _ entry)).trans time⟩

/-- Physical execution of the linked text. The sole guest hypothesis is
a trial on the wire generated here. No uniformity of wire lengths, reply
shape on error, or initial scratch contents is required. -/
theorem placed_call (T : ℕ → ℕ)
    (b : VoteEnter.Pending hN x P base dst h r c p F (Signed.precision h) s.mem)
    (live : s.halted = false) (wf : WellFormed s)
    (here : Guest.Placed H s.pc (VoteEnter.linked s.pc Z))
    (trial : Spec.Trial Z (Signed.wire (c.query hN x P h r)) (T P) total correct) :
    let q := c.query hN x P h r
    let k := Signed.precision h
    let pc := s.pc + 119
    let u := inputSize h (addressBits F) (addressBits pc) Z.length (addressBits (T P)) P.size
    let B := coefficient u * (P^2 + T P)
    ∃ (t : State) (μ : PMF (Exit Bool)),
      Runs (window h P p) enter s.mem (cost q) (writes dst p q)
        (fun m => m = t.mem ∧ VoteEnter.Complete hN x P base dst h r c p F k s.mem m) ∧
      PrefixIn enter s.mem (cost q) (writes dst p q) ∧
      run H (cost q) s = PMF.pure t ∧ t.pc = pc ∧
      Repeat.Run H Z F p (Vote.repetitions k) t (Signed.wire q) (T P) μ ∧
      μ.map Verdict.registerBit = Signed.oracle Z T P k q ∧
      Segment H s B (μ.map (Exit.after (cost q))) ∧
      ∀ y ∈ μ.support,
        cost q + y.ticks ≤ B ∧ y.state.time ≤ s.time + B ∧ y.state.peak ≤ s.peak + 2*B ∧
        y.state.pc = s.pc + (VoteEnter.linked s.pc Z).length ∧
        SameOutside (writes dst p q ∪ Repeat.scratch) s.mem y.state.mem ∧
        VoteEnter.Resident x P base dst h r c p F (Vote.repetitions k) y.state.mem := by
  intro q k pc u B
  obtain ⟨head, tail⟩ := VoteEnter.parts here
  obtain ⟨m, path, done⟩ := VoteEnter.enter_exact (W := window h P p) b le_rfl le_rfl
  obtain ⟨t, mem, pos, running, spans⟩ := path.steps s rfl
  subst m
  have atVote : t.pc = pc := pos
  have span := spans H live head pc le_rfl
  have member : t ∈ (run H (cost q) s).support := by
    rw [span.run, PMF.mem_support_pure_iff]
  have start := done.start (running live) (Verdict.run_wellFormed H _ wf member)
  have placed : Guest.Placed H t.pc (Repeat.code t.pc Z) := by rw [atVote]; exact tail
  obtain ⟨μ, call⟩ := Repeat.repeat_call placed start trial
  obtain ⟨fuel, clock⟩ := wire_bound Z T h pc b.legal b.layout.wire
  have enough : cost q + Repeat.steps (Signed.wire q).length (T P) (Vote.repetitions k) ≤ B :=
    (Nat.add_comm ..).le.trans fuel
  have seg := (call.physical.prepend span.run).weaken enough
  refine ⟨t, μ, path.runs ⟨rfl, done⟩, path.writes, span.run, atVote, call, call.answer, seg, ?_⟩
  intro y hy
  have back := call.valid y hy
  have clock' : y.state.time ≤ s.time + B := by
    have guest := back.timeBound
    rw [atVote] at guest
    refine guest.trans ((Nat.add_le_add_right span.time _).trans ?_)
    rw [Nat.add_assoc, Nat.add_comm ((window h P p).unit pc * _)]
    exact Nat.add_le_add_left clock _
  have exit : Exit.after (cost q) y ∈ (μ.map (Exit.after (cost q))).support :=
    (PMF.mem_support_map_iff ..).mpr ⟨y, hy, rfl⟩
  have peak : y.state.peak ≤ s.peak + 2 * (y.state.time - s.time) :=
    peak_le_initial_plus_twice_elapsed H _ s _ wf (seg.physical (Exit.after (cost q) y) exit)
  refine ⟨seg.bounded (Exit.after (cost q) y) exit, clock', peak.trans (by omega), ?_,
    path.frame.union_trans back.same, done.after b.layout.low back⟩
  rw [back.next, atVote, VoteEnter.linked_length, Repeat.size, BoolCall.size]
  unfold pc
  omega

#print axioms VoteEnter.enter
#print axioms VoteEnter.linked
#print axioms Repeat.code
#print axioms wire_bound
#print axioms placed_call

end CVPRelease.VoteRate
