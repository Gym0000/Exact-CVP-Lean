import ExactCVP.ReleaseSVPBoostAmplify

/-!
# Finite adaptive executions

An ask node supplies a full-column query and receives the entire ordered
tape as well as its computed winner. At a child, even the dimensions can
change. A leaf can stop at any depth. Logs are observations of the run,
and the leaf carries an arbitrary customer result.
-/

namespace CVPRelease.SVPBoost

open Spec (Basis Coeff Shortest svpBits)
open LinftySVP.Algorithm (Program)
open CVP.Parameters (Cost HasRate)
open scoped ENNReal

/-- The rule can use the current tape in addition to all prior history
captured by the node. Rank zero has no query constructor. -/
structure Query where
  rows : ℕ
  rank : ℕ
  matrix : Basis rows rank
  pos : 0 < rank
  rule : Tape rank → Tie rank

namespace Query

variable (q : Query)

open ShortBits (width numBits denBits)

/-- Compute the observation budget without constructing the input stream. -/
def budget (τ : Cost) : ℕ := τ q.rank (2 * (width q.rows + width q.rank) + 4 +
  (2 * (numBits q.matrix + denBits q.matrix) + 4 * (q.rows * q.rank)))

theorem budget_eq (τ : Cost) : q.budget τ = τ q.rank (svpBits q.matrix).length := by
  rw [budget, ShortBits.svp_length_eq, ShortBits.width_eq, ShortBits.width_eq]

noncomputable def law (S : Program) (τ : Cost) (k : ℕ) := tapes S q.matrix (q.budget τ) k

def winner (xs : Tape q.rank) := select q.matrix q.pos (q.rule xs) xs

def Honest (S : Program) (τ : Cost) := Trial S q.matrix (q.budget τ)

theorem safe (full : LinearIndependent ℚ q.matrix.col) (xs : Tape q.rank) :
    Safe q.matrix q.pos (q.winner xs) :=
  select_safe _ _ _ full xs

theorem shortest {xs : Tape q.rank} (h : Hit q.matrix xs) :
    Shortest q.matrix (q.winner xs) := by
  obtain ⟨z, hz, best⟩ := h
  exact select_hit _ _ _ hz best

end Query

/-- The answer is recomputed from this record, so it cannot disagree with
the tape passed to the continuation. -/
structure Record where
  q : Query
  xs : Tape q.rank

namespace Record

def hit (r : Record) : Prop := Hit r.q.matrix r.xs

def optimal (r : Record) : Prop := Shortest r.q.matrix (r.q.winner r.xs)

def valid (S : Program) (τ : Cost) (k : ℕ) (r : Record) : Prop :=
  LinearIndependent ℚ r.q.matrix.col ∧ r.xs ∈ (r.q.law S τ k).support ∧
    Safe r.q.matrix r.q.pos (r.q.winner r.xs)

theorem hit_optimal {r : Record} (h : r.hit) : r.optimal := r.q.shortest h

end Record

/-- A proof argument stated entirely in terms of the executable Gram–Schmidt
data. It is erased at run time. No rank test is inserted in the selector. -/
def Ranked {m n : ℕ} (Q : Basis m n) : Prop :=
  ∀ i, (Scalar.Fraction.encode (Projector.squares Q i)).le
    (Scalar.Fraction.encode RationalChart.Exact.zero) = false

theorem ranked_iff {m n : ℕ} (Q : Basis m n) :
    Ranked Q ↔ LinearIndependent ℚ Q.col := by
  rw [CVPBase.linearIndependent_iff_gsLengthSq_pos]
  simp only [Ranked, Scalar.Fraction.le_eq, RationalChart.Exact.zero_eq, Projector.squares_eq,
    decide_eq_false_iff_not, not_le]

theorem Ranked.full {m n : ℕ} {Q : Basis m n} (h : Ranked Q) :
    LinearIndependent ℚ Q.col := (ranked_iff _).mp h

inductive Plan (α : Type) : ℕ → Type where
  | done {u : ℕ} (a : α) : Plan α u
  | ask {u : ℕ} (q : Query) (full : Ranked q.matrix)
      (next : Tape q.rank → Coeff q.rank → Plan α u) : Plan α (u+1)

abbrev Log (α : Type) := List Record × α

def prepend {α : Type} (r : Record) (v : Log α) : Log α := (r :: v.1, v.2)

def All {α : Type} (P : Record → Prop) (v : Log α) : Prop := ∀ r ∈ v.1, P r

def Fails {α : Type} (P : Record → Prop) : Set (Log α) := {v | ¬ All P v}

variable {α : Type} {u k : ℕ} {S : Program} {τ : Cost}

namespace Plan

/-- Exact bind at every node, with no special branch for unsuccessful replies. -/
noncomputable def run (S : Program) (τ : Cost) (k : ℕ) : {u : ℕ} → Plan α u → PMF (Log α)
  | _, .done a => PMF.pure ([], a)
  | _, .ask q _ next => (q.law S τ k).bind fun xs =>
      (run S τ k (next xs (q.winner xs))).map (prepend ⟨q, xs⟩)

/-- Only the public trial contract on reached nodes. No property of the
selected answers is required, including on histories with earlier failures. -/
def Honest (S : Program) (τ : Cost) (k : ℕ) : {u : ℕ} → Plan α u → Prop
  | _, .done _ => True
  | _, .ask q _ next => q.Honest S τ ∧ ∀ xs ∈ (q.law S τ k).support,
      Honest S τ k (next xs (q.winner xs))

theorem honest_of_uniform (sol : ∀ q : Query, LinearIndependent ℚ q.matrix.col → q.Honest S τ)
    (k : ℕ) (p : Plan α u) :
    p.Honest S τ k := by
  induction p with
  | done => trivial
  | ask q rank next ih => exact ⟨sol q rank.full, fun xs _ => ih xs _⟩

theorem run_ask (q : Query) (full : Ranked q.matrix)
    (next : Tape q.rank → Coeff q.rank → Plan α u) :
    (ask q full next).run S τ k = (q.law S τ k).bind fun xs =>
      ((next xs (q.winner xs)).run S τ k).map (prepend ⟨q, xs⟩) := rfl

theorem support_ask (q : Query) (full : Ranked q.matrix)
    (next : Tape q.rank → Coeff q.rank → Plan α u)
    (v : Log α) :
    v ∈ ((ask q full next).run S τ k).support ↔
      ∃ xs ∈ (q.law S τ k).support, ∃ w ∈ ((next xs (q.winner xs)).run S τ k).support,
        prepend ⟨q, xs⟩ w = v := by
  simp only [run_ask, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]

/-- On every supported run, all recorded queries were sampled with the
right length and kernel, and every answer is safe, even after earlier misses. -/
theorem run_support (p : Plan α u) {v : Log α} (hv : v ∈ (p.run S τ k).support) :
    v.1.length ≤ u ∧ All (Record.valid S τ k) v := by
  induction p generalizing v with
  | done a =>
    rw [run, PMF.mem_support_pure_iff] at hv
    subst v
    simp [All]
  | ask q rank next ih =>
    obtain ⟨xs, hx, w, hw, rfl⟩ := (support_ask q rank next v).mp hv
    obtain ⟨len, valid⟩ := ih xs _ hw
    exact ⟨Nat.succ_le_succ len,
      List.forall_mem_cons.mpr ⟨⟨rank.full, hx, q.safe rank.full xs⟩, valid⟩⟩

private theorem tail_event {r : Record} {P : Record → Prop} (good : P r) :
    (prepend (α := α) r) ⁻¹' Fails P = Fails P := by
  ext v
  simp [Fails, All, prepend, good]

/-- The union bound counts queries, not ranks. Independence is required
only for the trials inside the fresh conditional law at each node. -/
theorem union_bound (p : Plan α u) (h : p.Honest S τ k) :
    (p.run S τ k).toOuterMeasure (Fails Record.hit) ≤ (u : ℝ≥0∞) * error k := by
  induction p with
  | done a => simp [run, Fails, All]
  | @ask u q rank next ih =>
    obtain ⟨sol, children⟩ := h
    rw [run_ask, Nat.cast_succ, add_mul, one_mul, add_comm]
    refine (bind_failure_le _ _ {xs | ¬ Hit q.matrix xs} _ ?_).trans
      (add_le_add (miss_le q.pos rank.full sol k) le_rfl)
    intro xs hx good
    have hit : Record.hit ⟨q, xs⟩ := not_not.mp good
    rw [PMF.toOuterMeasure_map_apply, tail_event hit]
    exact ih xs _ (children xs hx)

theorem nonshortest_le (p : Plan α u) (h : p.Honest S τ k) :
    (p.run S τ k).toOuterMeasure (Fails Record.optimal) ≤
      (u : ℝ≥0∞) * ((1 : ℝ≥0∞) / 3) ^ k := by
  refine le_trans ((p.run S τ k).toOuterMeasure.mono ?_) (p.union_bound h)
  exact fun _ bad good => bad (fun r hr => Record.hit_optimal (good r hr))

/-- Keep all hits, all selected answers and the complete support guarantees
on one event. The returned value need not reveal the history. -/
theorem all_hits (p : Plan α u) (h : p.Honest S τ k) :
    1 - (u : ℝ≥0∞) * error k ≤ (p.run S τ k).toOuterMeasure {v |
      v.1.length ≤ u ∧ All (Record.valid S τ k) v ∧ All Record.hit v ∧ All Record.optimal v} := by
  have prob := success_of_error (p.run S τ k) {v | All Record.hit v} (p.union_bound h)
  refine prob.trans ((p.run S τ k).toOuterMeasure_mono ?_)
  rintro v ⟨good, hv⟩
  obtain ⟨len, valid⟩ := p.run_support hv
  exact ⟨len, valid, good, fun r hr => Record.hit_optimal (good r hr)⟩

/-- A stochastic final customer can inspect the entire log. It only has
to justify its remaining error on supported histories with all hits. -/
theorem bind_le {β : Type} (p : Plan α u) (h : p.Honest S τ k)
    (K : Log α → PMF β) (E : Set β) {e : ℝ≥0∞}
    (good : ∀ v ∈ (p.run S τ k).support, All Record.hit v → All Record.optimal v →
      (K v).toOuterMeasure E ≤ e) :
    ((p.run S τ k).bind K).toOuterMeasure E ≤ (u : ℝ≥0∞) * error k + e := by
  refine (bind_failure_le _ _ (Fails Record.hit) E ?_).trans (add_le_add (p.union_bound h) le_rfl)
  intro v hv hhit
  have hits : All Record.hit v := not_not.mp hhit
  exact good v hv hits (fun r hr => Record.hit_optimal (hits r hr))

end Plan

theorem uniform {ρ : ℝ} (solver : Spec.ExactSVP S ρ) :
    ∃ τ : Cost, HasRate τ ρ ∧ ∀ q : Query, LinearIndependent ℚ q.matrix.col → q.Honest S τ := by
  obtain ⟨τ, rate, h⟩ := solver
  exact ⟨τ, rate, fun q full => by rw [Query.Honest, Query.budget_eq]; exact h _ _ _ q.pos full⟩

/-- One cost function works simultaneously for every finite adaptive plan. -/
theorem adaptive {ρ : ℝ} (solver : Spec.ExactSVP S ρ) :
    ∃ τ : Cost, HasRate τ ρ ∧ ∀ (α : Type) (u k : ℕ) (p : Plan α u),
      (p.run S τ k).toOuterMeasure (Fails Record.hit) ≤ (u : ℝ≥0∞) * error k ∧
      (p.run S τ k).toOuterMeasure (Fails Record.optimal) ≤ (u : ℝ≥0∞) * error k ∧
      1 - (u : ℝ≥0∞) * error k ≤ (p.run S τ k).toOuterMeasure {v |
        v.1.length ≤ u ∧ All (Record.valid S τ k) v ∧ All Record.hit v ∧ All Record.optimal v} := by
  obtain ⟨τ, rate, trial⟩ := uniform solver
  refine ⟨τ, rate, ?_⟩
  intro α u k p
  have h := p.honest_of_uniform trial k
  exact ⟨p.union_bound h, p.nonshortest_le h, p.all_hits h⟩

#print axioms Query.budget_eq
#print axioms Query.safe
#print axioms Query.shortest
#print axioms Record.hit_optimal
#print axioms Ranked.full
#print axioms Plan.honest_of_uniform
#print axioms Plan.run_ask
#print axioms Plan.tail_event
#print axioms Plan.nonshortest_le
#print axioms Plan.all_hits
#print axioms uniform
#print axioms Query.budget
#print axioms Query.winner
#print axioms Ranked
#print axioms ranked_iff
#print axioms Plan
#print axioms prepend
#print axioms Plan.support_ask
#print axioms Plan.run_support
#print axioms Plan.union_bound
#print axioms Plan.bind_le
#print axioms adaptive

end CVPRelease.SVPBoost
