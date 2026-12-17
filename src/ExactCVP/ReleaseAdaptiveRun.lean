import ExactCVP.ReleaseAdaptiveTree

/-!
# Returning execution contracts

Forgetting the records does not discard the actual return state or tick
count. Both the memory law and the continuation equation concern this same
distribution. Peak space is charged from the initial live state.
-/

namespace CVPRelease.Adaptive

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured CVPRelease.Flow

variable {P k : ℕ} {α : Type} {M : Host P α} {Z : Program} {T : ℕ → ℕ}
  {s : State} {tree : Walk.Tree P α} {μ : PMF (Exit α)} {ν : PMF (Exit (Record P α))}
  {cap : Charge} {law : PMF α} {x : Exit α}

def Budget.total (b : Budget) (n : ℕ) : Charge := ⟨b.ticks n, b.time n⟩

/-- Reading the result needs only the returned physical memory. -/
def Host.output (M : Host P α) (x : Exit α) := M.read x.state.mem

structure Endpoint (M : Host P α) (s : State) (cap : Charge) (x : Exit α) : Prop
    extends Done M x.value x.state where
  same : SameOutside M.frame s.mem x.state.mem
  ticks : x.ticks ≤ cap.ticks
  clock : x.state.time ≤ s.time + cap.time
  elapsed : x.state.peak ≤ s.peak + 2 * (x.state.time - s.time)
  peak : x.state.peak ≤ s.peak + 2 * cap.time
  sparse : space x.state.mem ≤ s.peak + 2 * (x.state.time - s.time)

theorem endpoint (wf : WellFormed s) (seg : Segment M.program s cap.ticks μ)
    (hx : x ∈ μ.support) (done : Done M x.value x.state)
    (same : SameOutside M.frame s.mem x.state.mem) (time : x.state.time ≤ s.time + cap.time) :
    Endpoint M s cap x := by
  have peak := peak_le_initial_plus_twice_elapsed M.program _ _ _ wf (seg.physical x hx)
  exact ⟨done, same, seg.bounded x hx, time, peak, by omega,
    le_trans (show space x.state.mem ≤ x.state.peak from done.well) peak⟩

/-- Common interface for a tree and for a tree preceded by a random draw. -/
structure Execution (M : Host P α) (s : State) (cap : Charge) (law : PMF α)
    (μ : PMF (Exit α)) : Prop where
  physical : Segment M.program s cap.ticks μ
  marginal : μ.map Exit.value = law
  valid : ∀ x ∈ μ.support, Endpoint M s cap x

theorem Execution.readLaw (h : Execution M s cap law μ) : μ.map M.output = law := by
  rw [← h.marginal]
  exact Repeat.map_on fun x hx => (h.valid x hx).read

/-- Every output mass is unchanged by requiring all the endpoint checks
and observing the result directly in memory. -/
theorem Execution.mass (h : Execution M s cap law μ) (a : α) :
    μ.toOuterMeasure {x | Endpoint M s cap x ∧ M.output x = a} = law a := by
  rw [← h.readLaw, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext x
  exact ⟨fun hx => ⟨hx.1.2, hx.2⟩, fun hx => ⟨⟨h.valid x hx.2, hx.1⟩, hx.2⟩⟩

/-- The next instruction is left to the caller. Each return resumes with
its own residual fuel, even at the minimum common observation budget. -/
theorem Execution.resume (h : Execution M s cap law μ) (n : ℕ) (hn : cap.ticks ≤ n) :
    run M.program n s = μ.bind (fun x => run M.program (n - x.ticks) x.state) :=
  h.physical.resume n hn

/-- Project a recorded exit without executing any instructions. -/
def project (z : Exit (Record P α)) : Exit α := ⟨z.value.result, z.state, z.ticks⟩

structure Run (M : Host P α) (Z : Program) (T : ℕ → ℕ) (k : ℕ)
    (tree : Walk.Tree P α) (s : State) (μ : PMF (Exit α)) : Prop
    extends Execution M s (M.budget.total tree.depth) (tree.eval (Signed.oracle Z T P k)) μ where
  recorded : ∃ ν, Recorded M Z T k tree s ν ∧ μ = ν.map project

theorem Recorded.run (h : Recorded M Z T k tree s ν) (wf : WellFormed s) :
    Run M Z T k tree s (ν.map project) := by
  have seg : Segment M.program s (M.budget.total tree.depth).ticks (ν.map project) :=
    h.physical.map Record.result
  refine ⟨⟨seg, ?_, ?_⟩, ν, h, rfl⟩
  · rw [PMF.map_comp]
    exact h.result
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    have path := h.valid z hz
    exact endpoint wf seg ((PMF.mem_support_map_iff ..).mpr ⟨z, hz, rfl⟩)
      path.done path.frame (path.depth_bounds le_rfl).2

/-- Physical execution of any legal adaptive tree, at any represented
live state of this host. Only the three local connectors are supplied. -/
theorem execute_tree (calls : Signed.Calls Z T) (sim : Connectors M Z T k)
    (legal : tree.Legal) (ready : Ready M tree s) :
    ∃ μ, Run M Z T k tree s μ := by
  obtain ⟨_, h⟩ := record calls sim legal ready
  exact ⟨_, h.run ready.well⟩

theorem Run.history (h : Run M Z T k tree s μ) (hx : x ∈ μ.support) :
    ∃ r, Path M Z T k tree s ⟨r, x.state, x.ticks⟩ ∧ r.result = x.value := by
  obtain ⟨ν, recd, eq⟩ := h.recorded
  rw [eq] at hx
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
  exact ⟨z.value, recd.valid z hz, rfl⟩

/-- Explicit depth estimate and pathwise sums for the same physical exit. -/
theorem Run.bounds (h : Run M Z T k tree s μ) (hx : x ∈ μ.support) :
    x.state.time ≤ s.time + tree.depth * M.budget.nodeTime + M.budget.leaf.time ∧
    x.state.peak ≤ s.peak + 2 * (x.state.time - s.time) ∧
    ∃ (vs : List (Turn P)) (d : Charge), tree.Trace (vs.map Turn.answer) x.value ∧ vs.length ≤ tree.depth ∧
      x.ticks = (vs.map Turn.ticks).sum + d.ticks ∧
      x.state.time = s.time + (vs.map Turn.time).sum + d.time ∧
      x.ticks ≤ M.budget.ticks vs.length ∧ x.state.time ≤ s.time + M.budget.time vs.length := by
  have ok := h.valid x hx
  obtain ⟨r, hist, result⟩ := h.history hx
  refine ⟨?_, ok.elapsed, r.turns, r.leaf, ?_, hist.length, hist.exact.1, hist.exact.2,
    hist.bounds⟩
  · rw [Nat.add_assoc]
    exact ok.clock
  · rw [← result]
    exact hist.trace

/-- A direct formulation with the continuation equation and the exact
kernel, convenient for callers that do not need intermediate records. -/
theorem physical (calls : Signed.Calls Z T) (sim : Connectors M Z T k)
    (legal : tree.Legal) (ready : Ready M tree s) :
    ∃ μ : PMF (Exit α), Segment M.program s (M.budget.ticks tree.depth) μ ∧
      μ.map Exit.value = tree.eval (Signed.oracle Z T P k) ∧
      μ.map M.output = tree.eval (Signed.oracle Z T P k) ∧
      (∀ x ∈ μ.support, Endpoint M s (M.budget.total tree.depth) x ∧
        ∃ r, Path M Z T k tree s ⟨r,x.state,x.ticks⟩ ∧ r.result = x.value) ∧
      ∀ n ≥ M.budget.ticks tree.depth, run M.program n s =
        μ.bind (fun x => run M.program (n-x.ticks) x.state) := by
  obtain ⟨μ, h⟩ := execute_tree calls sim legal ready
  exact ⟨μ, h.physical, h.marginal, h.readLaw, fun x hx => ⟨h.valid x hx, h.history hx⟩, h.resume⟩

#print axioms endpoint
#print axioms Execution.mass
#print axioms Execution.resume
#print axioms execute_tree
#print axioms Run.bounds
#print axioms physical

end CVPRelease.Adaptive
