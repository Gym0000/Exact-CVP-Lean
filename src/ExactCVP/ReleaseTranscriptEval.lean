import ExactCVP.ReleaseSigned

/-!
# Adaptive evaluation with RAM state lists

A kernel produces a list of states on the current physical query. The vote
of this very list selects the continuation. The experiment keeps the initial
multiplier, the ordered record of the visited calls, and the leaf result.
The state type and memory lookup are parameters here. The signed law
specializes them to full RAM states and their sparse memory.
-/

namespace CVPRelease.Transcript

open scoped ENNReal

variable {P : ℕ} {α β σ : Type}

/-- One decision, including all the original solver executions for it. -/
structure Batch (P : ℕ) (σ : Type) where
  query : Walk.Query P
  states : List σ

/-- The query and bit consumed by the adaptive program. -/
def Batch.reply (mem : σ → ℕ → ℤ) (x : Batch P σ) : Walk.Query P × Bool :=
  (x.query, Vote.pathVote mem x.states)

/-- A single experiment outcome. The multiplier has precisely the experiment's bit width. -/
structure Run (P bits : ℕ) (σ α : Type) where
  multiplier : Fin (Nat.pow 2 bits)
  batches : List (Batch P σ)
  result : α

/-- A state list distribution for each query. No correctness premise is needed. -/
abbrev StateKernel (P : ℕ) (σ : Type) := Walk.Query P → PMF (List σ)

noncomputable section

variable (mem : σ → ℕ → ℤ)

/-- Project one batch to its majority. -/
def answers (K : StateKernel P σ) : Walk.Kernel P := fun q => (K q).map (Vote.pathVote mem)

/-- Sample only at a visited call. The recursive draw uses the branch selected by
this batch, even if the same query occurred earlier. -/
def eval (K : StateKernel P σ) : Walk.Tree P α → PMF (List (Batch P σ) × α)
  | .leaf a => PMF.pure ([], a)
  | .call q f => (K q).bind fun ss =>
      (eval K (f (Vote.pathVote mem ss))).map fun y => (⟨q, ss⟩ :: y.1, y.2)

/-- Forgetting the batches gives the ordinary adaptive evaluation exactly. -/
theorem eval_map (K : StateKernel P σ) (t : Walk.Tree P α) :
    (eval mem K t).map Prod.snd = t.eval (answers mem K) := by
  induction t with
  | leaf => rw [eval, PMF.pure_map, Walk.Tree.eval]
  | call q f ih =>
    rw [eval, PMF.map_bind, Walk.Tree.eval, answers, PMF.bind_map]
    congr 1
    funext ss
    rw [PMF.map_comp]
    exact ih (Vote.pathVote mem ss)

/-- On a legal plan it suffices to match the bit kernel on legal inputs. -/
theorem eval_map_of_legal (K : StateKernel P σ) (L : Walk.Kernel P)
    (eq : ∀ q, Walk.Valid q → (K q).map (Vote.pathVote mem) = L q)
    {t : Walk.Tree P α} (ht : t.Legal) : (eval mem K t).map Prod.snd = t.eval L := by
  rw [eval_map]
  induction t with
  | leaf => rfl
  | call q f ih =>
    rw [Walk.Tree.Legal] at ht
    rw [Walk.Tree.eval, Walk.Tree.eval, show answers mem K q = L q from eq q ht.1]
    exact congrArg (PMF.bind _) (funext fun b => ih b (ht.2 b))

/-- A sequencing boundary concatenates the two records in execution order. -/
theorem eval_chain (K : StateKernel P σ) (t : Walk.Tree P α) (f : α → Walk.Tree P β) :
    eval mem K (t.chain f) = (eval mem K t).bind fun x =>
      (eval mem K (f x.2)).map fun y => (x.1 ++ y.1, y.2) := by
  induction t with
  | leaf a =>
    rw [Walk.Tree.chain, eval, PMF.pure_bind]
    exact (PMF.map_id _).symm
  | call q g ih =>
    simp only [Walk.Tree.chain, eval, ih, PMF.map_bind, PMF.bind_bind, PMF.bind_map,
      PMF.map_comp, Function.comp_def, List.cons_append]

/-- Replay and pointwise kernel support characterize every possible record. -/
theorem eval_support_iff (K : StateKernel P σ) (t : Walk.Tree P α)
    (xs : List (Batch P σ)) (a : α) :
    (xs, a) ∈ (eval mem K t).support ↔
      t.Trace (xs.map (Batch.reply mem)) a ∧ ∀ x ∈ xs, x.states ∈ (K x.query).support := by
  induction t generalizing xs with
  | leaf y =>
    rw [eval, PMF.mem_support_pure_iff]
    constructor
    · rintro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨.leaf _, by simp⟩
    · rintro ⟨tr, _⟩
      cases xs <;> cases tr
      rfl
  | call q f ih =>
    rw [eval, PMF.mem_support_bind_iff]
    constructor
    · rintro ⟨ss, hs, ht⟩
      obtain ⟨⟨ys, b⟩, hy, eq⟩ := (PMF.mem_support_map_iff ..).mp ht
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      obtain ⟨tr, rest⟩ := (ih (Vote.pathVote mem ss) ys).mp hy
      exact ⟨.call tr, List.forall_mem_cons.mpr ⟨hs, rest⟩⟩
    · rintro ⟨tr, hall⟩
      cases xs with
      | nil => cases tr
      | cons x xs =>
        obtain ⟨hs, rest⟩ := List.forall_mem_cons.mp hall
        obtain ⟨p, ss⟩ := x
        rw [List.map_cons, Batch.reply] at tr
        cases tr with
        | call tail =>
          refine ⟨ss, hs, (PMF.mem_support_map_iff ..).mpr ?_⟩
          exact ⟨(xs, a), (ih (Vote.pathVote mem ss) xs).mpr ⟨tail, rest⟩, rfl⟩

/-- Draw the multiplier once, then retain the record for precisely that plan. -/
def experiment (K : StateKernel P σ) (e : Walk.Experiment P α) : PMF (Run P e.bits σ α) :=
  (Walk.uniform (Nat.two_pow_pos e.bits)).bind fun r =>
    (eval mem K (e.plan r)).map fun y => ⟨r, y.1, y.2⟩

theorem experiment_map (K : StateKernel P σ) (e : Walk.Experiment P α) :
    (experiment mem K e).map Run.result = e.eval (answers mem K) := by
  rw [experiment, PMF.map_bind, Walk.Experiment.eval]
  congr 1
  funext r
  rw [PMF.map_comp]
  exact eval_map mem K (e.plan r)

theorem experiment_multiplier (K : StateKernel P σ) (e : Walk.Experiment P α) :
    (experiment mem K e).map Run.multiplier = Walk.uniform (Nat.two_pow_pos e.bits) := by
  rw [experiment, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  exact (congrArg (PMF.bind _) (funext fun r =>
    PMF.map_const (eval mem K (e.plan r)) r)).trans (PMF.bind_pure _)

theorem experiment_support_iff (K : StateKernel P σ) (e : Walk.Experiment P α)
    (u : Run P e.bits σ α) :
    u ∈ (experiment mem K e).support ↔
      (e.plan u.multiplier).Trace (u.batches.map (Batch.reply mem)) u.result ∧
      ∀ x ∈ u.batches, x.states ∈ (K x.query).support := by
  rw [experiment, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨r, _, hr⟩
    obtain ⟨⟨xs, a⟩, hm, rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact (eval_support_iff mem K (e.plan r) xs a).mp hm
  · intro h
    refine ⟨u.multiplier, ?_, (PMF.mem_support_map_iff ..).mpr
      ⟨(u.batches, u.result), (eval_support_iff ..).mpr h, rfl⟩⟩
    rw [PMF.mem_support_iff, Walk.uniform_apply]
    exact ENNReal.inv_ne_zero.mpr (by finiteness)

/-! ## Point probabilities -/

/-- If both draws can be recovered from their record, exactly one summand
contributes at each of the two draws. -/
private theorem record_mass {γ : Type} (p : PMF α) (k : α → PMF β)
    (record : α → β → γ)
    (inj : ∀ {a b c d}, record a b = record c d → a = c ∧ b = d) (a : α) (b : β) :
    (p.bind fun i => (k i).map (record i)) (record a b) = p a * k a b := by
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · rw [ite_eq_left rfl]
    · intro d hd
      exact ite_eq_right fun h => hd (inj h).2.symm
  · intro c hc
    have miss : record a b ∉ ((k c).map (record c)).support := by
      intro hm
      obtain ⟨d, _, h⟩ := (PMF.mem_support_map_iff ..).mp hm
      exact hc (inj h).1
    rw [(PMF.apply_eq_zero_iff ..).mpr miss, mul_zero]

/-- The first draw contributes exactly its mass, with the remainder evaluated
on the branch chosen by its own vote. -/
theorem eval_call_mass (K : StateKernel P σ) (q : Walk.Query P) (f : Bool → Walk.Tree P α)
    (ss : List σ) (xs : List (Batch P σ)) (a : α) :
    eval mem K (.call q f) (⟨q, ss⟩ :: xs, a) =
      K q ss * eval mem K (f (Vote.pathVote mem ss)) (xs, a) := by
  rw [eval]
  refine record_mass (γ := List (Batch P σ) × α) (K q)
    (fun s => eval mem K (f (Vote.pathVote mem s)))
    (fun s y => (Batch.mk q s :: y.1, y.2)) ?_ ss (xs, a)
  intro s y t z h
  obtain ⟨cons, last⟩ := Prod.mk.inj h
  obtain ⟨head, tail⟩ := List.cons.inj cons
  exact ⟨congrArg Batch.states head, Prod.ext tail last⟩

/-- The product includes repeated visits to the same query with multiplicity. -/
theorem eval_mass (K : StateKernel P σ) {t : Walk.Tree P α} {xs : List (Batch P σ)} {a : α}
    (tr : t.Trace (xs.map (Batch.reply mem)) a) :
    eval mem K t (xs, a) = (xs.map fun x => K x.query x.states).prod := by
  induction xs generalizing t with
  | nil =>
    cases tr
    rw [eval]
    exact PMF.pure_apply_self _
  | cons x xs ih =>
    obtain ⟨q, ss⟩ := x
    rw [List.map_cons, Batch.reply] at tr
    cases tr with
    | call tail =>
      rw [eval_call_mass, ih tail, List.map_cons, List.prod_cons]

/-- The only factor before the adaptive draws is the uniform multiplier mass. -/
theorem experiment_mass (K : StateKernel P σ) (e : Walk.Experiment P α) (u : Run P e.bits σ α)
    (tr : (e.plan u.multiplier).Trace (u.batches.map (Batch.reply mem)) u.result) :
    experiment mem K e u = (↑(2 ^ e.bits : ℕ) : ℝ≥0∞)⁻¹ *
      (u.batches.map fun x => K x.query x.states).prod := by
  rw [experiment, ← eval_mass mem K tr, ← Walk.uniform_apply (Nat.two_pow_pos e.bits) u.multiplier]
  refine record_mass (Walk.uniform (Nat.two_pow_pos e.bits)) (fun r => eval mem K (e.plan r))
    (fun r y => Run.mk r y.1 y.2) ?_ u.multiplier (u.batches, u.result)
  intro r y s z h
  exact ⟨congrArg Run.multiplier h, Prod.ext (congrArg Run.batches h) (congrArg Run.result h)⟩

end

#print axioms Batch
#print axioms Run
#print axioms Vote.pathVote
#print axioms Batch.reply
#print axioms eval_map_of_legal
#print axioms eval_chain
#print axioms experiment_map
#print axioms experiment_multiplier
#print axioms experiment_support_iff
#print axioms experiment_mass

end CVPRelease.Transcript
