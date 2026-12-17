import ExactCVP.ReleaseTranscript
import ExactCVP.ReleaseAVWVectors
import ExactCVP.ReleaseChunks
import ExactCVP.ReleaseSplitInteger
import ExactCVP.ReleaseSplitProcedure

/-!
# Rectangular signed-block search with a closed triangle solver

* `rational` and `integer` build a search for any three nonempty tables and
  any positive block size. `Search.runWith` sequences the finite programs.
  Its interpretation with the solver kernel equals `Search.law` by
  `Search.runWith_law`.
* `triangle_split` obtains one uniform time function from `Spec.Triangle Z δ`.
  Its two guarantees apply simultaneously to all dimensions and block sizes.
* `Search.records` retains the actual executions. Every supported list has
  the prescribed order and per-block certificates, regardless of success.
  `Search.Certified.count`, `.calls`, `.time` and `.each_state` give bounds.
  `Search.Certified.verified` recovers the raw trace behind each non-abort.

This is a PMF caller. The time and peak charges concern the original solver
executions only. No physical implementation of the outer traversal is assumed.
-/

namespace CVPRelease.Split

open LinftySVP.Algorithm
open CVP.Checks.AVW.Vectors
open scoped ENNReal

variable {a b c d T D : ℕ} {Z : Program} {τ : ℕ → ℕ}

namespace Search

variable (S : Search a b c T)

/-- A block's lifted result is the exact marginal of its certified execution.
This includes aborts, nonoptimal points and coincidences due to padding. -/
theorem block_mass (calls : Signed.Calls Z τ) (g : BlockId a b c T)
    (out : Option (TripleIndex a b c)) :
    (S.fullTrial Z τ g).toOuterMeasure
      {u | S.Bounded Z τ ⟨g, u⟩ ∧ S.candidate g u.result = out} =
      S.trial Z τ g out := by
  rw [← S.recordTrial_map, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply, recordTrial, PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext u
  refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨?_, h.1⟩, h.2⟩⟩
  have support := h.2
  dsimp only [fullTrial] at support
  dsimp only [Bounded]
  exact Transcript.joint_bounds calls S.pos _ _ _ support

/-- One fixed block suffices for accuracy. The order and resource conclusions
apply separately to every supported record list, with no success premise. -/
structure Guarantee (Z : Program) (τ : ℕ → ℕ) (good : Set (TripleIndex a b c)) : Prop where
  fixed : ∃ g ∈ schedule a b c T, ∃ p ∈ good, (2 : ℝ≥0∞) / 3 ≤ S.trial Z τ g (some p)
  success : (2 : ℝ≥0∞) / 3 ≤ (S.law Z τ).toOuterMeasure good
  projection : (S.records Z τ).map S.output = S.law Z τ
  paths : ∀ xs ∈ (S.records Z τ).support, S.Certified Z τ xs
  joint : (2 : ℝ≥0∞) / 3 ≤ (S.records Z τ).toOuterMeasure
    {xs | S.Certified Z τ xs ∧ S.output xs ∈ good}

/-- Look up the actual transcript for any requested block. `exactly_once`
also excludes a second occurrence of this block in the record list. -/
theorem Certified.block {S : Search a b c T} {xs : List S.Entry}
    (h : S.Certified Z τ xs) (g : BlockId a b c T) :
    ∃ u : S.RunAt State g, Record.mk g u ∈ xs ∧
      Transcript.Bounds Z τ S.pos (S.weights g).ab (S.weights g).bc (S.weights g).ca u := by
  have hg := mem_schedule g
  rw [← h.order] at hg
  obtain ⟨⟨i, u⟩, hu, eq⟩ := List.mem_map.mp hg
  change i = g at eq
  subst i
  exact ⟨u, hu, h.each _ hu⟩

end Search

/-- Also allow an externally supplied positive common denominator. -/
theorem Input.guarantee (I : Input a b c d) (fit : I.Fits D) (hT : 0 < T)
    (calls : Signed.Calls Z τ) :
    (I.search D hT).Guarantee Z τ {p | I.Optimal p} := by
  let S := I.search D hT
  have hit := I.success fit hT calls
  refine ⟨I.fixed_hit fit hT calls, hit, S.records_output Z τ,
    fun _ hx => S.certified calls hx, ?_⟩
  rw [S.certified_mass calls]
  exact hit

theorem IntInput.guarantee (J : IntInput a b c d) (hT : 0 < T)
    (calls : Signed.Calls Z τ) :
    (J.search hT).Guarantee Z τ {p | J.Optimal p} := by
  obtain ⟨I, fit, same, _, ok⟩ := J.rational_model hT
  rw [← same, ← ok]
  exact I.guarantee fit hT calls

/-- Automatically clear every input denominator. -/
def rational (X : Table a d) (Y : Table b d) (W : Table c d)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hT : 0 < T) : Search a b c T :=
  let I : Input a b c d := ⟨X, Y, W, ha, hb, hc⟩
  I.search I.denominator hT

/-- Integer rows use the same signed experiment and require no scaling. -/
def integer (X : IntTable a d) (Y : IntTable b d) (W : IntTable c d)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hT : 0 < T) : Search a b c T :=
  let J : IntInput a b c d := ⟨X, Y, W, ha, hb, hc⟩
  J.search hT

theorem rational_guarantee (calls : Signed.Calls Z τ)
    (X : Table a d) (Y : Table b d) (W : Table c d)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hT : 0 < T) :
    (rational X Y W ha hb hc hT).Guarantee Z τ
      {p | ∀ q, score X Y W p ≤ score X Y W q} := by
  let I : Input a b c d := ⟨X, Y, W, ha, hb, hc⟩
  exact I.guarantee I.denominator_fits hT calls

theorem integer_guarantee (calls : Signed.Calls Z τ)
    (X : IntTable a d) (Y : IntTable b d) (W : IntTable c d)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hT : 0 < T) :
    (integer X Y W ha hb hc hT).Guarantee Z τ
      {p | ∀ q : TripleIndex a b c,
        (∑ r, (X p.1 r + Y p.2.1 r + W p.2.2 r)^2) ≤
          ∑ r, (X q.1 r + Y q.2.1 r + W q.2.2 r)^2} := by
  let J : IntInput a b c d := ⟨X, Y, W, ha, hb, hc⟩
  have h := J.guarantee hT calls
  simp only [IntInput.Optimal, IntInput.cost_eq] at h
  exact h

/-- A single closed LinftySVP triangle program supplies every block trial.
There is no hypothesis on relative table lengths, the size of entries, the
coordinate dimension, or the number or separation of optimal points. -/
theorem triangle_split {δ : ℝ} (hz : Spec.Triangle Z δ) :
    ∃ (τ : ℕ → ℕ) (K : ℕ), 0 < K ∧
      (∀ P : ℕ, 2 ≤ P → (τ P : ℝ) ≤ K * (P : ℝ)^((3 : ℝ) - δ)) ∧
      Signed.Calls Z τ ∧
      (∀ {a b c d T : ℕ} (X : Table a d) (Y : Table b d) (W : Table c d)
          (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hT : 0 < T),
        (rational X Y W ha hb hc hT).Guarantee Z τ
          {p | ∀ q, score X Y W p ≤ score X Y W q}) ∧
      (∀ {a b c d T : ℕ} (X : IntTable a d) (Y : IntTable b d) (W : IntTable c d)
          (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hT : 0 < T),
        (integer X Y W ha hb hc hT).Guarantee Z τ
          {p | ∀ q : TripleIndex a b c,
            (∑ r, (X p.1 r + Y p.2.1 r + W p.2.2 r)^2) ≤
              ∑ r, (X q.1 r + Y q.2.1 r + W q.2.2 r)^2}) := by
  obtain ⟨τ, K, pos, rate, calls⟩ := Signed.calls_of_triangle Z hz
  exact ⟨τ, K, pos, rate, calls, fun X Y W => rational_guarantee calls X Y W,
    fun X Y W => integer_guarantee calls X Y W⟩

#print axioms rational
#print axioms integer
-- The following are mathematical distributions and their correctness proofs.
#print axioms Search.trial
#print axioms Search.law
#print axioms Search.records
#print axioms Search.block_mass
#print axioms Search.Certified.block
#print axioms Input.guarantee
#print axioms IntInput.guarantee
#print axioms rational_guarantee
#print axioms integer_guarantee
#print axioms triangle_split

end CVPRelease.Split
