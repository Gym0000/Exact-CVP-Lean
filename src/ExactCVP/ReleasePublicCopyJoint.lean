import ExactCVP.ReleasePublicCopyDispatch

/-!
# Appending a deterministic halt to a joint distribution

The continuation keeps the prior value and adds its actual instruction
count to the path's clock. Neither a fixed duration for the prefix nor a
new sampling assumption for the suffix is needed.
-/

namespace CVPRelease.PublicCopy

open LinftySVP.Algorithm (Program State Memory run bits addressBits loadBits init WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered.Main (Text lowered Window ctl)
open RSA.RAM.Lib (rg)
open RSA.RAM.Lib.Compose (Runs)
open RSA.RAM.Lib.Build (Trace)
open RSA.Machine.Primitives

open CVPRelease.Flow
open LinftySVP.Algorithm (run_add step run_one run_halted)

variable {H : Program} {s t : State} {k b n : ℕ}

theorem step_paid (path : t ∈ (step H s).support) (live : t.halted = false) :
    s.halted = false ∧ s.time + 1 ≤ t.time := by
  unfold step FasterSVP.RAM.step at path
  split at path
  · rename_i halted
    obtain rfl := (PMF.mem_support_pure_iff ..).mp path
    exact absurd live (by simp [halted])
  · rename_i running
    refine ⟨Bool.eq_false_iff.mpr running, ?_⟩
    split at path
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp path
      cases live
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp path
      cases live
    · obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp path
      simp [FasterSVP.RAM.State.advance, FasterSVP.RAM.Instr.cost]
    · rename_i op _ _ _
      obtain rfl := (PMF.mem_support_pure_iff ..).mp path
      change s.time+1 ≤ s.time + op.cost s.mem
      cases op <;> simp only [FasterSVP.RAM.Instr.cost] <;> omega

/-- A live breakpoint cannot use out-of-code fall-through to gain free steps. -/
theorem live_ticks (path : t ∈ (run H k s).support) (live : t.halted = false) :
    s.time + k ≤ t.time := by
  induction k generalizing t with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff ..).mp path
    exact le_rfl
  | succ k ih =>
    rw [run_add] at path
    obtain ⟨u, first, last⟩ := (PMF.mem_support_bind_iff ..).mp path
    rw [run_one] at last
    obtain ⟨running, cost⟩ := step_paid last live
    have := ih first running
    omega

abbrev Reply (n : ℕ) := Option (Spec.Coeff n)
abbrev Return (n : ℕ) := Exit (Reply n)

/-- The value is carried unchanged. The new counter records the actual
number of RAM steps including halt, even for the early failure branch. -/
def attach (duration : Reply n → ℕ) (f : Return n → State) (x : Return n) : Return n :=
  ⟨x.value, f x, x.ticks+(duration x.value+1)⟩

/-- Each supported output is tied to the live state it came from, the exact
halt opcode, its write prefix, and the remaining time in the common budget. -/
def Ends (H : Program) (b : ℕ) (duration : Reply n → ℕ) (x : Return n) (t : State) : Prop :=
  x.state.halted = false ∧ ∃ pc C E,
    Halted H x.state t (duration x.value) pc C E (Assembly.writeback x.value) ∧
    duration x.value+1 ≤ C ∧ x.state.time+C ≤ b

structure Joint (H : Program) (s : State) (b : ℕ) (duration : Reply n → ℕ)
    (μ ν : PMF (Return n)) : Prop where
  coupling : ∃ f : Return n → State, ν = μ.map (attach duration f) ∧
    ∀ x ∈ μ.support, Ends H b duration x (f x)
  run : Segment H s (b+1) ν
  marginal : ν.map Exit.value = μ.map Exit.value
  allPaths : ∀ y ∈ ν.support, y.state.halted = true ∧ y.state.time ≤ b ∧
    Spec.Stores y.state.mem (Assembly.writeback y.value)

variable {μ ν : PMF (Return n)} {duration : Reply n → ℕ}

/-- The function selected here is a proof witness for actual deterministic
host executions. Its value off the support never appears in the law. -/
theorem joint_of_ends (start : Segment H s (b+1) μ)
    (tails : ∀ x ∈ μ.support, ∃ t, Ends H b duration x t) :
    ∃ ν, Joint H s b duration μ ν := by
  classical
  let f (x : Return n) := if hx : x ∈ μ.support then (tails x hx).choose else x.state
  have spec (x : Return n) (hx : x ∈ μ.support) : Ends H b duration x (f x) := by
    simp only [f, dite_eq_left hx]
    exact (tails x hx).choose_spec
  have bound (x : Return n) (hx : x ∈ μ.support) :
      x.ticks+(duration x.value+1) ≤ b := by
    obtain ⟨live, _, _, _, _, fuel, time⟩ := spec x hx
    have := live_ticks (start.physical x hx) live
    omega
  refine ⟨μ.map (attach duration f), ⟨f, rfl, spec⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact (bound x hx).trans (Nat.le_succ _)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    obtain ⟨_, _, _, _, h, _, _⟩ := spec x hx
    change f x ∈ (run H (x.ticks+(duration x.value+1)) s).support
    rw [run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨x.state, start.physical x hx, h.member⟩
  · intro N hn
    rw [start.resume N hn, PMF.bind_map]
    apply Flow.bind_on
    intro x hx
    obtain ⟨_, _, _, _, h, _, _⟩ := spec x hx
    have := bound x hx
    exact (h.later (show duration x.value+1 ≤ N-x.ticks by omega)).trans
      (run_halted H _ (f x) h.stopped).symm
  · rw [PMF.map_comp]
    rfl
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    obtain ⟨_, _, _, _, h, _, time⟩ := spec x hx
    exact ⟨h.stopped, h.time.trans time, h.stores⟩

/-- All larger observation horizons see the very same distribution. -/
theorem Joint.law (h : Joint H s b duration μ ν) (hk : b+1 ≤ k) :
    LinftySVP.Algorithm.run H k s = ν.map Exit.state := by
  rw [h.run.resume k hk, PMF.map]
  exact Flow.bind_on fun y hy => run_halted H _ y.state (h.allPaths y hy).1

/-- Every event of the mathematical return value has unchanged mass. -/
theorem Joint.mass (h : Joint H s b duration μ ν) (good : Set (Reply n)) :
    ν.toOuterMeasure {y | y.value ∈ good} = μ.toOuterMeasure {x | x.value ∈ good} := by
  obtain ⟨f, rfl, _⟩ := h.coupling
  rw [PMF.toOuterMeasure_map_apply]
  rfl

end CVPRelease.PublicCopy

#print axioms CVPRelease.PublicCopy.live_ticks
#print axioms CVPRelease.PublicCopy.joint_of_ends
#print axioms CVPRelease.PublicCopy.Joint.law
#print axioms CVPRelease.PublicCopy.Joint.mass
