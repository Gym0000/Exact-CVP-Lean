import ExactCVP.ReleaseSplitTrials

/-!
# Full transcripts of the rectangular search

Every block keeps its own multiplier, adaptive batches, terminal RAM states and
optional result. The schedule fixes the order of the records, even on total
abort. Only executions of the closed triangle program are charged here.
-/

namespace CVPRelease.Split.Search

open LinftySVP.Algorithm
open CVP.Checks.AVW.Minimum CVP.Checks.AVW.Vectors
open scoped ENNReal

variable {a b c T : ℕ} {Z : Program} {τ : ℕ → ℕ}
variable (S : Search a b c T)

/-- Each block has its own padded side and multiplier width. The deterministic
projections work for any state type. The probability law below uses full RAM states. -/
abbrev RunAt (σ : Type) (g : BlockId a b c T) :=
  let w := S.weights g
  Transcript.Run (padSize T (height (encode w.ab w.bc w.ca)))
    (S.plan g).bits σ (Option (Coord T))

structure Record (σ : Type) where
  block : BlockId a b c T
  run : S.RunAt σ block

abbrev Entry := S.Record State

variable {σ : Type}

def answer (e : S.Record σ) : Option (TripleIndex a b c) :=
  S.candidate e.block e.run.result

def output (xs : List (S.Record σ)) : TripleIndex a b c := S.choose (xs.map S.answer)

/-- Full executions in chronological order, with multiplicity. -/
def states (xs : List (S.Record σ)) : List σ := xs.flatMap fun e => e.run.states

def bits (g : BlockId a b c T) : ℕ :=
  let w := S.weights g
  height (encode w.ab w.bc w.ca)

def callLimit (g : BlockId a b c T) : ℕ :=
  28 * S.bits g * Vote.repetitions (Signed.precision (S.bits g))

def timeLimit (τ : ℕ → ℕ) (g : BlockId a b c T) : ℕ :=
  S.callLimit g * τ (padSize T (S.bits g))

/-- The imported replay, legality, execution and cost guarantees, specialized
to exactly the matrices and the states carried by this entry. -/
def Bounded (Z : Program) (τ : ℕ → ℕ) (e : S.Entry) : Prop :=
  let w := S.weights e.block
  Transcript.Bounds Z τ S.pos w.ab w.bc w.ca e.run

structure Certified (Z : Program) (τ : ℕ → ℕ) (xs : List S.Entry) : Prop where
  order : xs.map Record.block = schedule a b c T
  each : ∀ e ∈ xs, S.Bounded Z τ e

noncomputable section

/-- The closed solver is run on each visited query of this particular block. -/
def fullTrial (Z : Program) (τ : ℕ → ℕ) (g : BlockId a b c T) : PMF (S.RunAt State g) :=
  let w := S.weights g
  Transcript.joint Z τ S.pos w.ab w.bc w.ca

def recordTrial (Z : Program) (τ : ℕ → ℕ) (g : BlockId a b c T) : PMF S.Entry :=
  (S.fullTrial Z τ g).map (Record.mk g)

/-- Joint law of all the actual block trials. -/
def records (Z : Program) (τ : ℕ → ℕ) : PMF (List S.Entry) :=
  drawAll (S.recordTrial Z τ) (schedule a b c T)

theorem recordTrial_map (Z : Program) (τ : ℕ → ℕ) (g : BlockId a b c T) :
    (S.recordTrial Z τ g).map S.answer = S.trial Z τ g := by
  rw [recordTrial, PMF.map_comp]
  dsimp only [trial, fullTrial]
  rw [← Transcript.joint_map, PMF.map_comp]
  rfl

/-- Forgetting the records preserves even the correlations between all the
optional candidates. No correctness hypothesis is used. -/
theorem records_map (Z : Program) (τ : ℕ → ℕ) :
    (S.records Z τ).map (List.map S.answer) = S.outcomes Z τ := by
  rw [records, drawAll_map, outcomes]
  exact congrArg (fun f => drawAll f (schedule a b c T)) (funext (S.recordTrial_map Z τ))

theorem records_output (Z : Program) (τ : ℕ → ℕ) :
    (S.records Z τ).map S.output = S.law Z τ := by
  rw [law, ← S.records_map, PMF.map_comp]
  rfl

theorem recordTrial_support (Z : Program) (τ : ℕ → ℕ) (g : BlockId a b c T) (e : S.Entry) :
    e ∈ (S.recordTrial Z τ g).support ↔
      e.block = g ∧ e.run ∈ (S.fullTrial Z τ e.block).support := by
  rw [recordTrial, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    dsimp only
    exact ⟨rfl, hu⟩
  · rintro ⟨rfl, hu⟩
    exact ⟨e.run, hu, rfl⟩

private theorem aligned {ι α : Type} (tag : α → ι) (ok : α → Prop)
    (is : List ι) (xs : List α) :
    List.Forall₂ (fun i x => tag x = i ∧ ok x) is xs ↔
      xs.map tag = is ∧ ∀ x ∈ xs, ok x := by
  induction is generalizing xs with
  | nil => cases xs <;> simp
  | cons i is ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [List.forall₂_cons, ih, List.map_cons, List.cons.injEq, List.forall_mem_cons]
      exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
        fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

/-- Exact support. The full trial condition can be expanded down to each
individual bit-string input and execution with `Transcript.joint_support_iff`. -/
theorem records_support (Z : Program) (τ : ℕ → ℕ) (xs : List S.Entry) :
    xs ∈ (S.records Z τ).support ↔
      xs.map Record.block = schedule a b c T ∧
      ∀ e ∈ xs, e.run ∈ (S.fullTrial Z τ e.block).support := by
  rw [records, drawAll_support]
  simp only [S.recordTrial_support]
  exact aligned Record.block (fun e : S.Entry => e.run ∈ (S.fullTrial Z τ e.block).support) _ _

theorem recordTrial_mass (Z : Program) (τ : ℕ → ℕ) (e : S.Entry) :
    S.recordTrial Z τ e.block e = S.fullTrial Z τ e.block e.run := by
  cases e with
  | mk g u =>
    rw [recordTrial, PMF.map_apply, tsum_eq_single u]
    · exact ite_eq_left rfl
    · intro v hv
      exact ite_eq_right fun eq => hv (eq_of_heq (Record.mk.inj eq).2).symm

/-- The joint mass is the product of the true transcript masses. Each factor
itself has the uniform multiplier and the execution factors of
`Transcript.joint_mass`. -/
theorem records_mass (Z : Program) (τ : ℕ → ℕ) (xs : List S.Entry)
    (order : xs.map Record.block = schedule a b c T) :
    S.records Z τ xs = (xs.map fun e => S.fullTrial Z τ e.block e.run).prod := by
  rw [records, ← order, drawAll_mass _ _ _ (List.length_map (f := Record.block))]
  clear order
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rw [List.map_cons, List.zipWith_cons_cons, List.prod_cons, ih, S.recordTrial_mass,
      List.map_cons, List.prod_cons]

theorem certified (calls : Signed.Calls Z τ) {xs : List S.Entry}
    (hx : xs ∈ (S.records Z τ).support) : S.Certified Z τ xs := by
  obtain ⟨order, each⟩ := (S.records_support Z τ xs).mp hx
  refine ⟨order, ?_⟩
  intro e he
  have support := each e he
  dsimp only [fullTrial] at support
  dsimp only [Bounded]
  exact Transcript.joint_bounds calls S.pos _ _ _ support

/-- Imposing all certificates and selecting by verified keys preserves the
probability of every output event, including every failure event. -/
theorem certified_mass (calls : Signed.Calls Z τ) (event : Set (TripleIndex a b c)) :
    (S.records Z τ).toOuterMeasure {xs | S.Certified Z τ xs ∧ S.output xs ∈ event} =
      (S.law Z τ).toOuterMeasure event := by
  rw [← S.records_output, PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext xs
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨S.certified calls h.2, h.1⟩, h.2⟩⟩

end

namespace Certified

variable {S : Search a b c T} {xs : List S.Entry}

/-- There is exactly one transcript per block triple, including the last partial blocks. -/
theorem count (h : S.Certified Z τ xs) :
    xs.length = (a ⌈/⌉ T) * (b ⌈/⌉ T) * (c ⌈/⌉ T) ∧
    xs.length * T^3 ≤ (a + T) * (b + T) * (c + T) := by
  have eq : xs.length = (schedule a b c T).length := by
    rw [← h.order, List.length_map]
  rw [eq]
  exact ⟨schedule_ceilings .., schedule_bound ..⟩

theorem exactly_once (h : S.Certified Z τ xs) (g : BlockId a b c T) :
    (xs.map Record.block).count g = 1 := by
  rw [h.order]
  exact List.count_eq_one_of_mem (schedule_nodup a b c T) (mem_schedule g)

theorem calls (h : S.Certified Z τ xs) :
    (S.states xs).length ≤ ((schedule a b c T).map S.callLimit).sum := by
  rw [states, List.length_flatMap, ← h.order, List.map_map]
  exact List.sum_le_sum fun e he => (show Transcript.Bounds _ _ _ _ _ _ _ from h.each e he).calls

/-- Sum the charges at the individual padded sides without any monotonicity
assumption on the time function. -/
theorem time (h : S.Certified Z τ xs) :
    ((S.states xs).map fun s => s.time).sum ≤ ((schedule a b c T).map (S.timeLimit τ)).sum := by
  rw [states, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
    ← h.order, List.map_map]
  exact List.sum_le_sum fun e he => Transcript.Bounds.time_bound (h.each e he)

theorem each_state (h : S.Certified Z τ xs) (s : State) (hs : s ∈ S.states xs) :
    ∃ e ∈ xs, s ∈ e.run.states ∧ s.halted = true ∧
      s.time ≤ τ (padSize T (S.bits e.block)) ∧ s.peak ≤ τ (padSize T (S.bits e.block)) := by
  obtain ⟨e, he, mem⟩ := List.mem_flatMap.mp hs
  exact ⟨e, he, mem, Transcript.Bounds.each (h.each e he) s mem⟩

end Certified

#print axioms Record
#print axioms answer
#print axioms output
#print axioms states
#print axioms bits
#print axioms callLimit
#print axioms timeLimit
#print axioms records_map
#print axioms records_output
#print axioms records_support
#print axioms records_mass
#print axioms certified
#print axioms certified_mass
#print axioms Certified.count
#print axioms Certified.exactly_once
#print axioms Certified.calls
#print axioms Certified.time
#print axioms Certified.each_state

end CVPRelease.Split.Search
