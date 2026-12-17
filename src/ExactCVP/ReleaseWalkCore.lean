import ExactCVP.ReleaseAVWMinimum
import ReleaseSpec
import Mathlib

namespace CVPRelease.Walk

open EndStatement CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open scoped ENNReal

variable {N P : ℕ}

abbrev Query (P : ℕ) := ExactTriangle.Instance P
abbrev Kernel (P : ℕ) := Query P → PMF Bool

/-- The three physical edge tables are AB, BC and AC, in that order. -/
def Valid (q : Query P) : Prop :=
  2 ≤ P ∧ Spec.Bounded q.1 ∧ Spec.Bounded q.2.1 ∧ Spec.Bounded q.2.2

def Yes (q : Query P) : Prop := Spec.Zero q.1 q.2.1 q.2.2

theorem yes_iff (q : Query P) : Yes q ↔ ExactTriangle.yes q := Iff.rfl

private theorem row_mem (E : Spec.Edge P) (i j : Fin P) :
    E i j ∈ rowByRow E :=
  List.mem_flatten.mpr ⟨List.ofFn (E i), List.mem_ofFn.mpr ⟨i, rfl⟩,
    List.mem_ofFn.mpr ⟨j, rfl⟩⟩

theorem valid_of_weights (q : Query P) (hp : 2 ≤ P)
    (bound : ∀ a ∈ ExactTriangle.input q, a.natAbs ≤ P^11) : Valid q := by
  change ∀ a ∈ rowByRow q.1 ++ rowByRow q.2.1 ++ rowByRow q.2.2, a.natAbs ≤ P^11 at bound
  exact ⟨hp, fun i j => bound _ (List.mem_append.mpr (.inl (List.mem_append.mpr
    (.inl (row_mem _ i j))))), fun i j => bound _ (List.mem_append.mpr (.inl
    (List.mem_append.mpr (.inr (row_mem _ i j))))), fun i j => bound _
    (List.mem_append.mpr (.inr (row_mem _ i j)))⟩

/-- No assumption on the current value, level, multiplier, or previous answers. -/
theorem input_valid (hN : 0 < N) (x : Block N) (hp : 2 ≤ P) {D : ℕ} (hd : 0 < D)
    (r l m : ℕ) {rhs : ℤ} (hr : rhs ∈ targets (blocks P)) :
    Valid (input hN x P D r l m rhs) := by
  have bound (A : Edge N) := hash_range hp (show 0 < (D : ℤ) by omega) r A
  exact valid_of_weights _ hp (weights hN hp (bound (firstEdge x l m))
    (bound (secondEdge x l)) (bound (thirdEdge x l)) hr)

/-! ## Finite adaptive programs

A call carries the physical instance. The continuation chooses the next
program using the bit just returned. The program contains no oracle for
truth, no objective minimum and no probability computations.
-/

inductive Tree (P : ℕ) (α : Type) where
  | leaf (a : α)
  | call (q : Query P) (next : Bool → Tree P α)

namespace Tree

variable {α β : Type}

def chain : Tree P α → (α → Tree P β) → Tree P β
  | .leaf a, k => k a
  | .call q f, k => .call q fun b => (f b).chain k

/-- Evaluate exactly the continuation selected by each fresh kernel draw. -/
noncomputable def eval (K : Kernel P) : Tree P α → PMF α
  | .leaf a => PMF.pure a
  | .call q f => (K q).bind fun b => (f b).eval K

theorem eval_chain (K : Kernel P) (t : Tree P α) (k : α → Tree P β) :
    (t.chain k).eval K = (t.eval K).bind (fun a => (k a).eval K) := by
  induction t with
  | leaf a => rw [chain, eval, PMF.pure_bind]
  | call q f ih => simp only [chain, eval, ih, PMF.bind_bind]

/-- Replay is a proof device for comparing to an ideal decision procedure. -/
def replay (answer : Query P → Bool) : Tree P α → α
  | .leaf a => a
  | .call q f => (f (answer q)).replay answer

theorem replay_chain (answer : Query P → Bool) (t : Tree P α) (k : α → Tree P β) :
    (t.chain k).replay answer = (k (t.replay answer)).replay answer := by
  induction t with
  | leaf a => rfl
  | call q f ih => rw [chain, replay, replay, ih]

/-- A trace allows completely arbitrary replies, even to repeated queries. -/
inductive Trace : Tree P α → List (Query P × Bool) → α → Prop where
  | leaf (a : α) : Trace (.leaf a) [] a
  | call {q : Query P} {f : Bool → Tree P α} {b : Bool} {xs : List (Query P × Bool)}
      {a : α} (tail : Trace (f b) xs a) : Trace (.call q f) ((q,b) :: xs) a

def depth : Tree P α → ℕ
  | .leaf _ => 0
  | .call _ f => max (f false).depth (f true).depth + 1

def Legal : Tree P α → Prop
  | .leaf _ => True
  | .call q f => Valid q ∧ ∀ b, (f b).Legal

theorem depth_chain (t : Tree P α) (k : α → Tree P β) {n : ℕ}
    (hk : ∀ a, (k a).depth ≤ n) : (t.chain k).depth ≤ t.depth + n := by
  induction t with
  | leaf a => simpa only [chain, depth, zero_add] using hk a
  | call q f ih =>
    rw [chain, depth, depth]
    have hf := ih false
    have ht := ih true
    omega

theorem legal_chain {t : Tree P α} {k : α → Tree P β} (ht : t.Legal)
    (hk : ∀ a, (k a).Legal) : (t.chain k).Legal := by
  induction t with
  | leaf a => exact hk a
  | call q f ih =>
    rw [Legal] at ht
    rw [chain, Legal]
    exact ⟨ht.1, fun b => ih b (ht.2 b)⟩

variable {t : Tree P α} {xs : List (Query P × Bool)} {a : α}

theorem Trace.length_le (tr : Trace t xs a) : xs.length ≤ t.depth := by
  induction tr with
  | leaf => exact le_rfl
  | @call q f b xs a _ ih =>
    rw [depth, List.length_cons]
    cases b <;> omega

theorem Trace.valid (tr : Trace t xs a) (legal : t.Legal) :
    ∀ qb ∈ xs, Valid qb.1 := by
  induction tr with
  | leaf => simp
  | call _ ih =>
    rw [Legal] at legal
    intro qb h
    rcases List.mem_cons.mp h with rfl | h
    · exact legal.1
    · exact ih (legal.2 _) qb h

/-- Every outcome with positive mass is realized by an actual sequence of calls. -/
theorem trace_of_support (K : Kernel P) (ha : a ∈ (t.eval K).support) :
    ∃ xs, t.Trace xs a ∧ ∀ qb ∈ xs, qb.2 ∈ (K qb.1).support := by
  induction t with
  | leaf y =>
    rw [eval, PMF.mem_support_pure_iff] at ha
    subst a
    exact ⟨[], .leaf y, by simp⟩
  | call q f ih =>
    rw [eval, PMF.mem_support_bind_iff] at ha
    obtain ⟨b, hb, ht⟩ := ha
    obtain ⟨xs, tr, hs⟩ := ih b ht
    refine ⟨(q,b) :: xs, .call tr, ?_⟩
    intro qb h
    rcases List.mem_cons.mp h with rfl | h
    · exact hb
    · exact hs qb h

end Tree

end CVPRelease.Walk
