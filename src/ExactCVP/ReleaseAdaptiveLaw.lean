import ExactCVP.ReleaseAdaptiveSigned

/-!
# Relating physical observations to the signed transcript

Two levels of comparison are useful. The ordered queries, majorities,
multiplier and result agree in distribution. For each physical history
there is also a supported full transcript matching every individual bit
inside every batch. This latter witness is a support statement only.
-/

namespace CVPRelease.Adaptive

open LinftySVP.Algorithm CVPRelease.Flow
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum

variable {P k bits : ℕ} {α : Type} {Z : Program} {T : ℕ → ℕ} {M : Host P α}
  {s : State} {v : Turn P} {tree : Walk.Tree P α} {z : Exit (Record P α)}

def answers (x : List (Transcript.Batch P State) × α) : Answers P α :=
  (x.1.map (Transcript.Batch.reply fun s => s.mem), x.2)

def view (u : Transcript.Run P bits State α) : Multiplier bits × Answers P α :=
  (u.multiplier, answers (u.batches, u.result))

theorem branchLaw_eq (Z : Program) (T : ℕ → ℕ) (k : ℕ) (tree : Walk.Tree P α) :
    (Transcript.eval (fun s : State => s.mem) (Transcript.kernel Z T P k) tree).map answers =
      branchLaw (Signed.oracle Z T P k) tree := by
  induction tree with
  | leaf => rw [Transcript.eval, PMF.pure_map, branchLaw]; rfl
  | call q f ih =>
    have law : (Transcript.kernel Z T P k q).map (Vote.pathVote fun s => s.mem) =
        Signed.oracle Z T P k q := congrFun (Transcript.kernel_answers Z T P k) q
    rw [Transcript.eval, PMF.map_bind, branchLaw, ← law, PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext ss
    simp only [Function.comp_apply, ← ih, PMF.map_comp]
    rfl

theorem experimentLaw_eq (Z : Program) (T : ℕ → ℕ) (k : ℕ) (e : Walk.Experiment P α) :
    (Transcript.experiment (fun s : State => s.mem) (Transcript.kernel Z T P k) e).map view =
      experimentLaw e (Signed.oracle Z T P k) := by
  rw [Transcript.experiment, PMF.map_bind, experimentLaw]
  apply congrArg (PMF.bind _)
  funext r
  rw [PMF.map_comp, ← branchLaw_eq, PMF.map_comp]
  rfl

/-- A witness for every individual reply of a physical majority loop.
Incorrect or malformed terminal memories are allowed by this relation. -/
def Matches (v : Turn P) (a : Transcript.Batch P State) : Prop :=
  a.query = v.query ∧ Vote.pathBits (fun s => s.mem) a.states = Repeat.replies v.visits

theorem visit_states {H : Program} {pc F p τ : ℕ} {input : List Bool}
    (vs : List Repeat.Visit)
    (valid : ∀ u ∈ vs, Repeat.Visit.Valid H Z pc F p input τ u) :
    ∃ ss : List State, ss.length = vs.length ∧
      (∀ t ∈ ss, t ∈ (execute Z input (τ+1)).support) ∧
      Vote.pathBits (fun s => s.mem) ss = Repeat.replies vs := by
  induction vs with
  | nil => exact ⟨[], rfl, fun _ ht => False.elim (List.not_mem_nil ht), rfl⟩
  | cons u vs ih =>
    obtain ⟨head, rest⟩ := List.forall_mem_cons.mp valid
    obtain ⟨ρ, call, hy⟩ := head.supported
    have bit : u.bit ∈ (Vote.trialBit Z input τ).support := by
      rw [← call.law]
      exact (PMF.mem_support_map_iff ..).mpr ⟨u.reply, hy, rfl⟩
    obtain ⟨t, ht, value⟩ := (PMF.mem_support_map_iff ..).mp bit
    obtain ⟨ss, len, each, observed⟩ := ih rest
    exact ⟨t :: ss, congrArg Nat.succ len, List.forall_mem_cons.mpr ⟨ht, each⟩,
      congrArg₂ List.cons value observed⟩

theorem Turn.Valid.batch (h : v.Valid M Z T k s) :
    ∃ a : Transcript.Batch P State, Matches v a ∧
      a.reply (fun s => s.mem) = v.answer ∧
      a.states ∈ (Transcript.kernel Z T P k a.query).support := by
  obtain ⟨ss, len, each, obs⟩ := visit_states v.visits (fun u hu => (h.history.each u hu).1)
  refine ⟨⟨v.query, ss⟩, ⟨rfl, obs⟩, ?_, (Vote.mem_paths_iff ..).mpr
    ⟨len.trans h.vote.1, each⟩⟩
  change (v.query, Vote.pathVote (fun s : State => s.mem) ss) = (v.query, v.bit)
  rw [Vote.pathVote, obs, Vote.majorityList, show (Repeat.replies v.visits).length =
    Vote.repetitions k by rw [Repeat.replies, List.length_map, h.vote.1], ← h.vote.2]

theorem Path.batches (h : Path M Z T k tree s z) :
    ∃ bs : List (Transcript.Batch P State),
      List.Forall₂ Matches z.value.turns bs ∧
      bs.map (Transcript.Batch.reply fun s => s.mem) = z.value.turns.map Turn.answer ∧
      ∀ a ∈ bs, a.states ∈ (Transcript.kernel Z T P k a.query).support := by
  induction h with
  | leaf => exact ⟨[], .nil, rfl, fun _ ha => False.elim (List.not_mem_nil ha)⟩
  | call _ one _ ih =>
    obtain ⟨a, aligned, reply, support⟩ := one.batch
    obtain ⟨bs, paired, eq, all⟩ := ih
    exact ⟨a :: bs, .cons aligned paired, congrArg₂ List.cons reply eq,
      List.forall_mem_cons.mpr ⟨support, all⟩⟩

section Signed

variable {N : ℕ} {hN : 0 < N} {A B C : Edge N} {U : SignedHost A B C}
  {initCost : Charge} {ρ : PMF (Draw (Walk.signedTrial hN A B C).bits)}
  {μ : PMF (Exit (Option (Coord N)))}

/-- The same host segment as in signed_block, with the joint law of
multiplier, query sequence, register bits and outcome retained. -/
theorem signed_joint (h : SignedRun Z T hN A B C U s initCost ρ μ) :
    ∃ ν, Sampled U Z T (signedK A B C) (Walk.signedTrial hN A B C)
      s initCost (signedDepth A B C) ρ ν ∧ μ = ν.map output ∧
      ν.map report = (Transcript.joint Z T hN A B C).map view := by
  obtain ⟨ν, recd, eq⟩ := h.sampled
  exact ⟨ν, recd, eq, recd.law.trans (experimentLaw_eq Z T (signedK A B C)
    (Walk.signedTrial hN A B C)).symm⟩

/-- The evidence for one exit includes the exact two sums and a
matching bounded transcript. Its multiplier is the one returned by the
initial segment and each query corresponds to one physical turn. -/
def History (Z : Program) (T : ℕ → ℕ) (hN : 0 < N) (A B C : Edge N) (U : SignedHost A B C)
    (ρ : PMF (Draw (Walk.signedTrial hN A B C).bits)) (y : Exit (Option (Coord N))) : Prop :=
    ∃ x ∈ ρ.support, ∃ z : Exit (Record (padSize N (height (encode A B C))) (Option (Coord N))),
      Path U Z T (signedK A B C) ((Walk.signedTrial hN A B C).plan x.value) x.state z ∧
      y = output (combine x z) ∧ z.value.turns.length ≤ 28 * height (encode A B C) ∧
      y.ticks = x.ticks + (z.value.turns.map Turn.ticks).sum + z.value.leaf.ticks ∧
      y.state.time = x.state.time + (z.value.turns.map Turn.time).sum + z.value.leaf.time ∧
      ∃ u ∈ (Transcript.joint Z T hN A B C).support,
        Transcript.Bounds Z T hN A B C u ∧ u.multiplier = x.value ∧ u.result = y.value ∧
        List.Forall₂ Matches z.value.turns u.batches

/-- On each supported exit the chosen multiplier, actual sequence of
calls, and every single vote are consistent with a bounded full transcript.
The host clock and ticks still refer to the original physical path. -/
theorem signed_history (calls : Signed.Calls Z T)
    (h : SignedRun Z T hN A B C U s initCost ρ μ) {y : Exit (Option (Coord N))}
    (hy : y ∈ μ.support) :
    History Z T hN A B C U ρ y := by
  obtain ⟨x, hx, z, path, eq, depth, ticks, clock⟩ := h.history hy
  obtain ⟨bs, paired, replies, all⟩ := path.batches
  let u : Transcript.SignedRun hN A B C := ⟨x.value, bs, z.value.result⟩
  have support : u ∈ (Transcript.joint Z T hN A B C).support := by
    apply (Transcript.joint_support_iff ..).mpr
    constructor
    · change ((Walk.signedTrial hN A B C).plan x.value).Trace
        (bs.map (Transcript.Batch.reply fun s => s.mem)) z.value.result
      rw [replies]
      exact path.trace
    · exact fun a ha => (Vote.mem_paths_iff ..).mp (all a ha)
  refine ⟨x, hx, z, path, eq, depth, ticks, clock, u, support,
    Transcript.joint_bounds calls hN A B C support, rfl, ?_, paired⟩
  rw [eq]
  rfl

end Signed

#print axioms branchLaw_eq
#print axioms experimentLaw_eq
#print axioms visit_states
#print axioms Turn.Valid.batch
#print axioms Path.batches
#print axioms signed_joint
#print axioms signed_history

end CVPRelease.Adaptive
