import ExactCVP.ReleaseVerdictBounds

/-!
# The decision law at the live caller return

The tail consumes a path-dependent number of instructions. The caller
retains a distribution of actual states together with their exact ticks.
The resumption law uses those ticks, so it does not run into later caller
instructions to pad shorter paths.
-/

namespace CVPRelease.Verdict

open LinftySVP.Algorithm Guest Simulation CVPRelease.Flow

variable {H G : Program} {s : State} {F base T : ℕ} {x : List Bool} {xs : List ℕ}
  {total correct : Memory → Prop} {μ : PMF (Exit Mark)} {ν : PMF (Exit Bool)}

/-- A deterministic continuation of a coupled segment, with a different
exact length allowed at every supported intermediate state. -/
theorem extend_segment {α β : Type} {q : PMF (Exit α)} {B C : ℕ}
    (first : Segment H s B q) (k : Exit α → ℕ) (out : Exit α → Exit β)
    (next : ∀ y ∈ q.support, k y ≤ C ∧ (out y).ticks = y.ticks + k y ∧
      run H (k y) y.state = PMF.pure (out y).state) :
    Segment H s (B+C) (q.map out) := by
  constructor
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨hk, ticks, _⟩ := next y hy
    rw [ticks]
    exact Nat.add_le_add (first.bounded y hy) hk
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨_, ticks, path⟩ := next y hy
    rw [ticks, run_add]
    exact (PMF.mem_support_bind_iff ..).mpr
      ⟨y.state, first.physical y hy, by rw [path, PMF.mem_support_pure_iff]⟩
  · intro N hn
    rw [first.resume N (by omega), PMF.bind_map]
    apply CVPRelease.Flow.bind_on
    intro y hy
    obtain ⟨hk, ticks, path⟩ := next y hy
    have early := first.bounded y hy
    change run H (N - y.ticks) y.state = run H (N - (out y).ticks) (out y).state
    rw [ticks, ← Nat.sub_sub]
    conv_lhs => rw [← Nat.add_sub_of_le (show k y ≤ N - y.ticks by omega),
      run_add, path, PMF.pure_bind]

/-- Projection from the physical answer register after the guest is gone. -/
def registerBit (z : Exit Bool) : Bool := decide (z.state.mem 229 = 1)

/-- Guarantees on every supported live exit of one complete invocation. -/
structure Returned (F base n T : ℕ) (s : State) (xs : List ℕ) (z : Exit Bool) : Prop where
  live : z.state.halted = false
  next : z.state.pc = boundary base n + (code (boundary base n)).length
  well : WellFormed z.state
  answer : z.state.mem 229 = word z.value
  regs : Regs F 0 z.state.mem
  clean : Clean F z.state.mem
  frame : Frame F s.mem z.state.mem
  time : z.state.time ≤ s.time + allowance F base n T xs
  peak : z.state.peak ≤ s.peak + 2 * allowance F base n T xs

/-- The physical segment can be resumed at any sufficiently large fuel.
Its bit marginal includes the entire probability mass of malformed replies. -/
structure Contract (H G : Program) (F base : ℕ) (s : State) (x : List Bool)
    (xs : List ℕ) (T : ℕ) (ν : PMF (Exit Bool)) : Prop where
  physical : Segment H s (fuel xs.length T) ν
  exactLaw : ν.map Exit.value = Vote.trialBit G x T
  returned : ∀ z ∈ ν.support, Returned F base G.length T s xs z

theorem Contract.registerLaw (h : Contract H G F base s x xs T ν) :
    ν.map registerBit = Vote.trialBit G x T := by
  rw [← h.exactLaw, PMF.map, PMF.map]
  apply CVPRelease.Flow.bind_on
  intro z hz
  have reg : registerBit z = z.value := by
    rw [registerBit, (h.returned z hz).answer]
    cases z.value <;> decide
  simp only [Function.comp_apply, reg]

/-- Append the tail to an invocation certificate. The last conjunct
records which physical path and journal supplied each returned answer. -/
theorem finish_contract (h : Invoke.Contract H G F base s x xs T total μ)
    (hf : 257 ≤ F) (well : WellFormed s)
    (place : Placed H (boundary base G.length) (code (boundary base G.length))) :
    ∃ ν : PMF (Exit Bool), Contract H G F base s x xs T ν ∧
      ∀ z ∈ ν.support, ∃ y ∈ μ.support,
        z.value = Vote.observe y.value.guest.mem ∧ z.ticks = y.ticks + steps y.value.journal.length ∧
        TailRun H (boundary base G.length) F y.value.guest.mem y.value.journal y.state z.state := by
  classical
  have paths (y : Exit Mark) : ∃ t : State, y ∈ μ.support →
      TailRun H (boundary base G.length) F y.value.guest.mem y.value.journal y.state t := by
    by_cases hy : y ∈ μ.support
    · obtain ⟨start, live, _, _, _, _, reg, im, _⟩ := h.returned y hy
      obtain ⟨t, ht⟩ := run_tail hf live start place reg im
      exact ⟨t, fun _ => ht⟩
    · exact ⟨y.state, fun member => False.elim (hy member)⟩
  choose finish path using paths
  let k (y : Exit Mark) := steps y.value.journal.length
  let out (y : Exit Mark) : Exit Bool :=
    ⟨Vote.observe y.value.guest.mem, finish y, y.ticks + k y⟩
  have seg : Segment H s (fuel xs.length T) (μ.map out) := by
    apply extend_segment h.physical k out
    intro y hy
    obtain ⟨_, _, _, _, _, _, _, _, _, len, _⟩ := h.returned y hy
    refine ⟨?_, rfl, (path y hy).run_eq⟩
    dsimp only [k]
    rw [steps_eq, steps_eq]
    omega
  refine ⟨μ.map out, ⟨seg, ?_, ?_⟩, ?_⟩
  · rw [PMF.map_comp, Vote.trialBit, ← h.exactLaw, PMF.map_comp]
    rfl
  · intro z hz
    have member := seg.physical z hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨_, _, _, _, _, _, _, _, frame, _⟩ := h.returned y hy
    have tail := path y hy
    have clock := contract_elapsed h hy tail
    refine ⟨tail.live, tail.next, run_wellFormed H _ well member, tail.answer, tail.regs,
      tail.clean, frame.trans tail.frame, clock, ?_⟩
    have hp := peak_le_initial_plus_twice_elapsed H _ s _ well member
    change (finish y).peak ≤ s.peak + 2 * ((finish y).time - s.time) at hp
    change (finish y).peak ≤ _
    omega
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact ⟨y, hy, rfl, rfl, path y hy⟩

/-- Any trial with the existing local simulation and input ABI can
be read back and released, independently of its success predicate. -/
theorem invoke_verdict (one : One H G base F) (entry : Invoke.Entry F base s x xs)
    (trial : Spec.Trial G x T total correct)
    (place : Placed H (boundary base G.length) (code (boundary base G.length))) :
    ∃ ν : PMF (Exit Bool), Contract H G F base s x xs T ν := by
  obtain ⟨μ, h, _⟩ := Invoke.invoke one entry trial
  obtain ⟨ν, result, _⟩ := finish_contract h entry.high entry.well place
  exact ⟨ν, result⟩

#print axioms Contract.registerLaw
#print axioms finish_contract
#print axioms invoke_verdict

end CVPRelease.Verdict
