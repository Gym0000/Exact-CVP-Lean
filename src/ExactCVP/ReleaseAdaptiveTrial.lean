import ExactCVP.ReleaseAdaptiveRun

/-!
# A single physical multiplier followed by its adaptive plan

The multiplier's return state may be correlated with its value, cost and
tick count. The distribution of all later answers is derived afresh at
that state by the tree theorem. The prefix is executed just once.
-/

namespace CVPRelease.Adaptive

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured CVPRelease.Flow

abbrev Multiplier (bits : ℕ) := Fin (Nat.pow 2 bits)
abbrev Draw (bits : ℕ) := Exit (Multiplier bits)
abbrev Sample (P bits : ℕ) (α : Type) := Draw bits × Record P α

variable {P k n bits : ℕ} {α : Type} {M : Host P α} {Z : Program} {T : ℕ → ℕ}
  {s : State} {e : Walk.Experiment P α} {initCost : Charge}
  {ρ : PMF (Draw e.bits)} {μ : PMF (Exit α)} {ν : PMF (Exit (Sample P e.bits α))}

/-- The local contract of the separately constructed multiplier segment.
The representation is required only for the plan selected by this draw. -/
structure Initial (M : Host P α) (e : Walk.Experiment P α) (s : State)
    (initCost : Charge) (ρ : PMF (Draw e.bits)) : Prop where
  live : s.halted = false
  well : WellFormed s
  physical : Segment M.program s initCost.ticks ρ
  law : ρ.map Exit.value = Walk.uniform (Nat.two_pow_pos e.bits)
  valid : ∀ x ∈ ρ.support, x.state.halted = false ∧ M.node (e.plan x.value) x.state ∧
    SameOutside M.frame s.mem x.state.mem ∧ x.state.time ≤ s.time + initCost.time

theorem Initial.ready (h : Initial M e s initCost ρ) {x : Draw e.bits} (hx : x ∈ ρ.support) :
    Ready M (e.plan x.value) x.state :=
  ⟨(h.valid x hx).1, Verdict.run_wellFormed _ _ h.well (h.physical.physical x hx),
    (h.valid x hx).2.1⟩

def Budget.trial (b : Budget) (initCost : Charge) (n : ℕ) : Charge :=
  ⟨initCost.ticks + b.ticks n, initCost.time + b.time n⟩

def combine (x : Draw bits) (z : Exit (Record P α)) : Exit (Sample P bits α) :=
  ⟨(x, z.value), z.state, x.ticks + z.ticks⟩

def report (z : Exit (Sample P bits α)) : Multiplier bits × Answers P α :=
  (z.value.1.value, z.value.2.turns.map Turn.answer, z.value.2.result)

def output (z : Exit (Sample P bits α)) : Exit α :=
  ⟨z.value.2.result, z.state, z.ticks⟩

noncomputable def experimentLaw (e : Walk.Experiment P α) (K : Walk.Kernel P) :
    PMF (Multiplier e.bits × Answers P α) :=
  (Walk.uniform (Nat.two_pow_pos e.bits)).bind fun r =>
    (branchLaw K (e.plan r)).map (Prod.mk r)

theorem experimentLaw_result (e : Walk.Experiment P α) (K : Walk.Kernel P) :
    (experimentLaw e K).map (fun p => p.2.2) = e.eval K := by
  rw [experimentLaw, PMF.map_bind, Walk.Experiment.eval]
  apply congrArg (PMF.bind _)
  funext r
  rw [PMF.map_comp]
  exact branchLaw_result _ _

/-- A joint observation retains the multiplier exit and all physical turns,
including the leaf path on an abort. -/
structure Sampled (M : Host P α) (Z : Program) (T : ℕ → ℕ) (k : ℕ)
    (e : Walk.Experiment P α) (s : State) (initCost : Charge) (n : ℕ)
    (ρ : PMF (Draw e.bits)) (ν : PMF (Exit (Sample P e.bits α))) : Prop where
  initial : Initial M e s initCost ρ
  depth : ∀ r, (e.plan r).depth ≤ n
  physical : Segment M.program s (M.budget.trial initCost n).ticks ν
  law : ν.map report = experimentLaw e (Signed.oracle Z T P k)
  valid : ∀ w ∈ ν.support, w.value.1 ∈ ρ.support ∧
    ∃ z, Path M Z T k (e.plan w.value.1.value) w.value.1.state z ∧ w = combine w.value.1 z

/-- The common depth bound is only used for observation fuel. No branch
is padded to the bound, and the chosen draw is never regenerated. -/
theorem sample (calls : Signed.Calls Z T) (sim : Connectors M Z T k)
    (initial : Initial M e s initCost ρ) (legal : ∀ r, (e.plan r).Legal)
    (depth : ∀ r, (e.plan r).depth ≤ n) :
    ∃ ν, Sampled M Z T k e s initCost n ρ ν := by
  obtain ⟨tail, good⟩ := select_on ρ
    (fun x => Recorded M Z T k (e.plan x.value) x.state)
    (fun x hx => record calls sim (legal x.value) (initial.ready hx))
  let keep (x : Draw e.bits) := (tail x).map (fun z => Exit.mk (x,z.value) z.state z.ticks)
  have suffix (x : Draw e.bits) (hx : x ∈ ρ.support) :
      Segment M.program x.state (M.budget.ticks n) (keep x) :=
    ((good x hx).physical.map (Prod.mk x)).weaken
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (depth x.value)) _)
  refine ⟨Flow.sequence ρ keep, initial, depth, initial.physical.seq suffix, ?_, ?_⟩
  · rw [Flow.sequence, PMF.map_bind, experimentLaw, ← initial.law, PMF.bind_map]
    apply Flow.bind_on
    intro x hx
    change ((keep x).map (Exit.after x.ticks)).map report =
      (branchLaw _ (e.plan x.value)).map (Prod.mk x.value)
    simp only [← (good x hx).law, keep, PMF.map_comp]
    rfl
  · intro w hw
    obtain ⟨x, hx, hw⟩ := (PMF.mem_support_bind_iff ..).mp hw
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact ⟨hx, z, (good x hx).valid z hz, rfl⟩

structure Trial (M : Host P α) (Z : Program) (T : ℕ → ℕ) (k : ℕ)
    (e : Walk.Experiment P α) (s : State) (initCost : Charge) (n : ℕ)
    (ρ : PMF (Draw e.bits)) (μ : PMF (Exit α)) : Prop
    extends Execution M s (M.budget.trial initCost n) (e.eval (Signed.oracle Z T P k)) μ where
  sampled : ∃ ν, Sampled M Z T k e s initCost n ρ ν ∧ μ = ν.map output

theorem Sampled.trial (h : Sampled M Z T k e s initCost n ρ ν) :
    Trial M Z T k e s initCost n ρ (ν.map output) := by
  have seg : Segment M.program s (M.budget.trial initCost n).ticks (ν.map output) :=
    h.physical.map (fun a => a.2.result)
  refine ⟨⟨seg, ?_, ?_⟩, ν, h, rfl⟩
  · rw [PMF.map_comp, ← experimentLaw_result, ← h.law, PMF.map_comp]
    rfl
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    obtain ⟨hx, z, path, eq⟩ := h.valid w hw
    apply endpoint h.initial.well seg ((PMF.mem_support_map_iff ..).mpr ⟨w, hw, rfl⟩)
    all_goals rw [eq]
    · exact path.done
    · exact (h.initial.valid _ hx).2.2.1.trans path.frame
    · have first := (h.initial.valid _ hx).2.2.2
      have rest := (path.depth_bounds (h.depth _)).2
      change z.state.time ≤ s.time + (initCost.time + M.budget.time n)
      exact rest.trans ((Nat.add_le_add_right first _).trans_eq (Nat.add_assoc ..))

theorem execute_trial (calls : Signed.Calls Z T) (sim : Connectors M Z T k)
    (initial : Initial M e s initCost ρ) (legal : ∀ r, (e.plan r).Legal)
    (depth : ∀ r, (e.plan r).depth ≤ n) :
    ∃ μ, Trial M Z T k e s initCost n ρ μ := by
  obtain ⟨_, h⟩ := sample calls sim initial legal depth
  exact ⟨_, h.trial⟩

/-- Recover the prefix and suffix that produced a given exit. Their ticks
sum exactly. The clock of the tail starts at the actual multiplier return. -/
theorem Trial.history (h : Trial M Z T k e s initCost n ρ μ) {y : Exit α}
    (hy : y ∈ μ.support) :
    ∃ x ∈ ρ.support, ∃ z : Exit (Record P α),
      Path M Z T k (e.plan x.value) x.state z ∧ y = output (combine x z) ∧
      z.value.turns.length ≤ n ∧
      y.ticks = x.ticks + (z.value.turns.map Turn.ticks).sum + z.value.leaf.ticks ∧
      y.state.time = x.state.time + (z.value.turns.map Turn.time).sum + z.value.leaf.time := by
  obtain ⟨_, recd, eq⟩ := h.sampled
  rw [eq] at hy
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  obtain ⟨hx, z, path, split⟩ := recd.valid w hw
  refine ⟨w.value.1, hx, z, path, congrArg output split,
    path.length.trans (recd.depth _), ?_, ?_⟩
  · conv_lhs => rw [split]
    simp only [output, combine, path.exact.1, Nat.add_assoc]
  · conv_lhs => rw [split]
    exact path.exact.2

#print axioms experimentLaw_result
#print axioms sample
#print axioms Sampled.trial
#print axioms execute_trial
#print axioms Trial.history

end CVPRelease.Adaptive
