import ExactCVP.ReleaseSplitRecords

/-!
# Traversal and verification of returned positions

`Search.runWith` is a deterministic caller parameterized by an interpreter
for the imported signed experiments. Its PMF interpretation is exactly the
search law. The trace lemmas also cover untrustworthy, nonminimal replies.
-/

namespace CVPRelease.Split

open LinftySVP.Algorithm
open CVP.Checks.AVW.Minimum CVP.Checks.AVW.Vectors

variable {a b c T : ℕ} {Z : Program} {τ : ℕ → ℕ}

/-- A count bound in units of whole trials, with no restriction on the lengths. -/
theorem schedule_div_bound (a b c : ℕ) (hT : 0 < T) :
    (schedule a b c T).length ≤ (a + T) * (b + T) * (c + T) / T^3 :=
  (Nat.le_div_iff_mul_le (Nat.pow_pos hT)).mpr (schedule_bound ..)

private theorem mapM_eq_drawAll {ι α : Type} (f : ι → PMF α) (is : List ι) :
    is.mapM f = drawAll f is := by
  induction is with
  | nil => rw [List.mapM_nil, drawAll]; rfl
  | cons i is ih => rw [List.mapM_cons, ih, drawAll]; rfl

namespace Search

variable (S : Search a b c T)

/-- Execute one signed experiment for each scheduled block. The interpreter
receives the padded side, precision and finite adaptive program for that block. -/
def runWith {m : Type → Type} [Monad m]
    (draw : ∀ P : ℕ, ℕ → Walk.Experiment P (Option (Coord T)) → m (Option (Coord T))) :
    m (TripleIndex a b c) :=
  S.choose <$> (schedule a b c T).mapM fun g =>
    S.candidate g <$> draw (padSize T (S.bits g)) (Signed.precision (S.bits g)) (S.plan g)

/-- Interpreting all the experiments with the closed solver gives the same
distribution, even if the solver has no accuracy guarantee. -/
theorem runWith_law (Z : Program) (τ : ℕ → ℕ) :
    S.runWith (m := PMF) (fun P k e => e.eval (Signed.oracle Z τ P k)) = S.law Z τ := by
  rw [runWith, mapM_eq_drawAll]
  rfl

/-- The two complete cases of the outer selector. This is independent of
all probability and resource assumptions, even for adversarial replies. -/
theorem output_cases {σ : Type} (xs : List (S.Record σ)) :
    ((∀ e ∈ xs, e.run.result = none) ∧ S.output xs = S.fallback) ∨
    ((∃ e ∈ xs, ∃ p, e.run.result = some p ∧ S.output xs = S.lift e.block p) ∧
      ∀ e ∈ xs, ∀ p, e.run.result = some p → S.key (S.output xs) ≤ S.key (S.lift e.block p)) := by
  have reported (e : S.Record σ) (he : e ∈ xs) (p : Coord T) (hp : e.run.result = some p) :
      some (S.lift e.block p) ∈ xs.map S.answer :=
    List.mem_map.mpr ⟨e, he, by rw [answer, hp]; rfl⟩
  by_cases all : ∀ e ∈ xs, e.run.result = none
  · refine .inl ⟨all, S.choose_abort ?_⟩
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rw [answer, all e he]
    rfl
  · push Not at all
    obtain ⟨e, he, nonempty⟩ := all
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp nonempty
    refine .inr ⟨?_, fun f hf q hq => (S.choose_reported (reported f hf q hq)).2⟩
    obtain ⟨f, hf, found⟩ := List.mem_map.mp (S.choose_reported (reported e he p hp)).1
    obtain ⟨q, hq, eq⟩ := Option.map_eq_some_iff.mp found
    exact ⟨f, hf, q, hq, eq.symm⟩

/-- Remove a terminal deterministic check while preserving the actual
query sequence and its possibly inconsistent answers. -/
private theorem trace_check {P : ℕ} {α β : Type} (t : Walk.Tree P α) (f : α → β)
    {qs : List (Walk.Query P × Bool)} {out : β}
    (tr : (t.chain fun x => .leaf (f x)).Trace qs out) :
    ∃ x, t.Trace qs x ∧ f x = out := by
  induction t generalizing qs with
  | leaf x =>
    rw [Walk.Tree.chain] at tr
    cases tr
    exact ⟨x, .leaf x, rfl⟩
  | call q k ih =>
    rw [Walk.Tree.chain] at tr
    cases tr with
    | @call _ _ b _ _ tail =>
      obtain ⟨x, path, eq⟩ := ih b tail
      exact ⟨x, .call path, eq⟩

/-- Even a nonoptimal candidate was obtained by verifying the precise encoded
value reached along the recorded RAM votes. This does not require that any
of those votes were correct. -/
theorem Certified.verified {S : Search a b c T} {xs : List S.Entry}
    (h : S.Certified Z τ xs) {e : S.Entry} (he : e ∈ xs)
    {p : Coord T} (hp : e.run.result = some p) :
    let w := S.weights e.block
    let x := encode w.ab w.bc w.ca
    let n := value x 0 p
    (Walk.block S.pos x (padSize T (height x)) (height x) e.run.multiplier.val).Trace
      (e.run.batches.map (Transcript.Batch.reply fun s => s.mem)) (some n) ∧
      verify S.pos x (some n) = some p ∧ decode S.pos n = p := by
  intro w x n
  have tr := Transcript.Bounds.trace (h.each e he)
  rw [hp] at tr
  obtain ⟨m, path, ok⟩ := trace_check
    (Walk.block S.pos x (padSize T (height x)) (height x) e.run.multiplier.val)
    (verify S.pos x) tr
  obtain ⟨eq, dec⟩ := verify_sound S.pos x ok
  subst m
  exact ⟨path, ok, dec⟩

end Search

#print axioms schedule_div_bound
#print axioms Search.runWith
#print axioms Search.runWith_law
#print axioms Search.output_cases
#print axioms Search.Certified.verified

end CVPRelease.Split
