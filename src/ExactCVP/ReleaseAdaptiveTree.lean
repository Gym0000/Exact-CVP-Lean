import ExactCVP.ReleaseAdaptiveTrace

/-!
# Induction for the physical adaptive law

Bind the distributions at the actual intermediate states, using a single
host at every depth. The only kernel used to predict the next bit is the
marginal of the placed majority loop. The proof retains the ordered queries
and register bits before taking the result marginal.
-/

namespace CVPRelease.Adaptive

open LinftySVP.Algorithm CVPRelease.Flow

variable {P k : ℕ} {α : Type} {M : Host P α} {Z : Program} {T : ℕ → ℕ}
  {s u : State} {tree : Walk.Tree P α} {μ : PMF (Exit (Record P α))}

abbrev Answers (P : ℕ) (α : Type) := List (Walk.Query P × Bool) × α

def push (q : Walk.Query P) (b : Bool) (x : Answers P α) : Answers P α :=
  ((q,b) :: x.1, x.2)

def observe (z : Exit (Record P α)) : Answers P α :=
  (z.value.turns.map Turn.answer, z.value.result)

/-- A refinement of tree evaluation that remembers the actual branch at
every visited node, in order, including repeated queries. -/
noncomputable def branchLaw (K : Walk.Kernel P) : Walk.Tree P α → PMF (Answers P α)
  | .leaf a => PMF.pure ([],a)
  | .call q f => (K q).bind fun b => (branchLaw K (f b)).map (push q b)

theorem branchLaw_result (K : Walk.Kernel P) (tree : Walk.Tree P α) :
    (branchLaw K tree).map Prod.snd = tree.eval K := by
  induction tree with
  | leaf => rw [branchLaw, PMF.pure_map, Walk.Tree.eval]
  | call q f ih =>
    rw [branchLaw, PMF.map_bind, Walk.Tree.eval]
    exact congrArg (PMF.bind _) (funext fun b => by rw [PMF.map_comp]; exact ih b)

/-- The suffix is needed only on support. Complete the function elsewhere
using any one of the existing witnesses. This choice occurs only in proofs. -/
theorem select_on {β γ : Type} (p : PMF β) (R : β → γ → Prop)
    (h : ∀ y ∈ p.support, ∃ z, R y z) : ∃ f : β → γ, ∀ y ∈ p.support, R y (f y) := by
  classical
  obtain ⟨a, ha⟩ := p.support_nonempty
  obtain ⟨z, _⟩ := h a ha
  have total (y : β) : ∃ v, y ∈ p.support → R y v := by
    by_cases hy : y ∈ p.support
    · obtain ⟨v, hv⟩ := h y hy
      exact ⟨v, fun _ => hv⟩
    · exact ⟨z, fun e => False.elim (hy e)⟩
  exact Classical.axiomOfChoice total

structure Recorded (M : Host P α) (Z : Program) (T : ℕ → ℕ) (k : ℕ)
    (tree : Walk.Tree P α) (s : State) (μ : PMF (Exit (Record P α))) : Prop where
  physical : Segment M.program s (M.budget.ticks tree.depth) μ
  law : μ.map observe = branchLaw (Signed.oracle Z T P k) tree
  valid : ∀ z ∈ μ.support, Path M Z T k tree s z

theorem Recorded.result (h : Recorded M Z T k tree s μ) :
    μ.map (fun z => z.value.result) = tree.eval (Signed.oracle Z T P k) := by
  rw [← branchLaw_result, ← h.law, PMF.map_comp]
  rfl

theorem record_leaf (sim : Connectors M Z T k) {a : α} (ready : Ready M (.leaf a) s) :
    ∃ μ, Recorded M Z T k (.leaf a) s μ := by
  obtain ⟨t, d, move, rep, read⟩ := sim.leaf a s ready
  let r : Record P α := ⟨[], a, d⟩
  refine ⟨PMF.pure ⟨r, t, d.ticks⟩, ?_, ?_, ?_⟩
  · have seg := (Flow.at_entry M.program t r).prepend move.path.run_eq
    rw [PMF.pure_map] at seg
    exact seg.weaken (by simpa only [Walk.Tree.depth, Budget.ticks, Nat.zero_mul,
      Nat.zero_add, Nat.add_zero] using move.bound.1)
  · rw [PMF.pure_map, branchLaw]
    rfl
  · intro z hz
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    exact .leaf ready move ⟨move.path.live, move.well ready.well, rep, read⟩

/-- The return connector and the selected subtree, viewed from the physical
end of the guest. The continuation budget is common to both Boolean exits. -/
structure Suffix (M : Host P α) (Z : Program) (T : ℕ → ℕ) (k : ℕ)
    (q : Walk.Query P) (f : Bool → Walk.Tree P α) (s : State) (d : Charge)
    (y : Exit Bool) (μ : PMF (Exit (Record P α))) : Prop where
  physical : Segment M.program y.state (M.budget.leave.ticks +
    M.budget.ticks (max (f false).depth (f true).depth)) μ
  law : μ.map observe =
    (branchLaw (Signed.oracle Z T P k) (f (Verdict.registerBit y))).map
      (push q (Verdict.registerBit y))
  valid : ∀ z ∈ μ.support, Path M Z T k (.call q f) s
    (Exit.after d.ticks (Exit.after y.ticks z))

variable {q : Walk.Query P} {f : Bool → Walk.Tree P α} {d : Charge} {F p : ℕ}
  {b : Bool} {ρ : PMF (Exit Bool)}

/-- The variable cost of dispatch is added to each realized suffix. -/
theorem record_suffix {v : Turn P} (ready : Ready M (.call v.query f) s)
    (one : v.Valid M Z T k s) (tail : Recorded M Z T k (f v.bit) v.next μ) :
    ∃ ν, Suffix M Z T k v.query f s v.enter v.reply ν := by
  have depth : (f v.bit).depth ≤ max (f false).depth (f true).depth := by
    cases v.bit
    · exact le_max_left _ _
    · exact le_max_right _ _
  have seg := (tail.physical.map v.cons).prepend one.move.path.run_eq
  refine ⟨_, seg.weaken (Nat.add_le_add one.move.bound.1
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ depth) _)), ?_, ?_⟩
  · change _ = (branchLaw (Signed.oracle Z T P k) (f v.bit)).map (push v.query v.bit)
    rw [PMF.map_comp, PMF.map_comp, ← tail.law, PMF.map_comp]
    rfl
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
    exact .call ready one (tail.valid a ha)

/-- Bind only at supported states. The output law uses the marginal of
the actual register, including both error and success mass. -/
theorem record_call (entry : Entry M Z T k q s u F p d)
    (call : Repeat.Boosted M.program Z F p k u (Signed.wire q) (T P) b ρ)
    {ν : Exit Bool → PMF (Exit (Record P α))}
    (next : ∀ y ∈ ρ.support, Suffix M Z T k q f s d y (ν y)) :
    Recorded M Z T k (.call q f) s ((Flow.sequence ρ ν).map (Exit.after d.ticks)) := by
  constructor
  · have seg := (call.run.physical.seq (fun y hy => (next y hy).physical)).prepend
      entry.move.path.run_eq
    apply seg.weaken
    have fuel : Repeat.steps (Signed.wire q).length (T P) (Vote.repetitions k) ≤
        M.budget.guest.ticks := entry.limit.1
    have pre := entry.move.bound.1
    rw [Walk.Tree.depth, Budget.ticks, Budget.ticks, Budget.nodeTicks, Nat.succ_mul]
    omega
  · have law : ρ.map Verdict.registerBit = Signed.oracle Z T P k q := call.law
    rw [PMF.map_comp, Flow.sequence, PMF.map_bind, branchLaw, ← law, PMF.bind_map]
    apply Flow.bind_on
    intro y hy
    rw [PMF.map_comp]
    exact (next y hy).law
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨y, hy, hw⟩ := (PMF.mem_support_bind_iff ..).mp hw
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
    exact (next y hy).valid a ha

/-- Induction step at a single query. This also permits testing a finite
client against a guest certified only on that specific input. -/
theorem record_node (sim : Connectors M Z T k) (valid : Walk.Valid q)
    (ready : Ready M (.call q f) s) (truth : b = true ↔ Walk.Yes q)
    (trial : Spec.Trial Z (Signed.wire q) (T P) (fun _ => True) (fun m => Spec.Stores m [b]))
    (ih : ∀ a t, Ready M (f a) t → ∃ μ, Recorded M Z T k (f a) t μ) :
    ∃ μ, Recorded M Z T k (.call q f) s μ := by
  obtain ⟨u, F, p, d, entry, dispatch⟩ := sim.call q f s valid ready
  obtain ⟨ρ, call⟩ := Repeat.boosted entry.placed entry.start trial
  have cont (y : Exit Bool) (hy : y ∈ ρ.support) :
      ∃ ν, Suffix M Z T k q f s d y ν := by
    have returned := call.run.valid y hy
    obtain ⟨t, e, move, rep⟩ := dispatch y returned
    have r : Ready M (f (Verdict.registerBit y)) t :=
      ⟨move.path.live, move.well returned.well, rep⟩
    obtain ⟨μ, tail⟩ := ih (Verdict.registerBit y) t r
    obtain ⟨vs, hist, _, tally, _, _⟩ := call.run.history hy
    let v : Turn P := ⟨q, F, p, u, y, vs, t, d, e⟩
    have one : v.Valid M Z T k s :=
      ⟨valid, entry, ⟨b, ρ, truth, call, hy⟩, returned, hist, tally, move⟩
    exact record_suffix ready one tail
  obtain ⟨ν, next⟩ := select_on ρ (Suffix M Z T k q f s d) cont
  exact ⟨_, record_call entry call next⟩

/-- Structural induction over the real tree. The induction hypothesis is
uniform in the live host state, so no solver independence or correctness
assumption is made on the state reached after any earlier reply. -/
theorem record (calls : Signed.Calls Z T) (sim : Connectors M Z T k)
    (legal : tree.Legal) (ready : Ready M tree s) :
    ∃ μ, Recorded M Z T k tree s μ := by
  induction tree generalizing s with
  | leaf => exact record_leaf sim ready
  | call q f ih =>
    rw [Walk.Tree.Legal] at legal
    obtain ⟨b, truth, cert⟩ := calls P q legal.1
    exact record_node sim legal.1 ready truth cert.trial (fun a _ r => ih a (legal.2 a) r)

#print axioms record_node
#print axioms observe
#print axioms branchLaw_result
#print axioms record_leaf
#print axioms record_suffix
#print axioms record_call
#print axioms record
#print axioms Recorded.result

end CVPRelease.Adaptive
