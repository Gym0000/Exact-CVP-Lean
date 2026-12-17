import ExactCVP.ReleaseFlagStep
import ExactCVP.ReleasePivot
import ExactCVP.ReleaseSVPBoost
import ExactCVP.ReleaseGreedyProbability
import ExactCVP.ReleaseGreedyBoundary

/-!
# Finite greedy basis reduction by adaptive projected SVP

* `program` is the executable, monad-polymorphic reference algorithm.
  Equal scores keep the incumbent, starting with a shortest unit column.
* `law_eq_program` instantiates the calls by the clipped standalone decoder.
  `prefixLaw_succ` and `batch_mass` specify adaptive sampling and independence.
* `output_spec` applies to every supported state for any guest and budget.
  `query_legal` and `replay_output` apply even to arbitrary answer tapes.
  `path_bounds` carries the input GS bound through each intermediate basis.
* `release` uses only full column rank and the public solver specification.
  `law_success` also gives exact projected minima on the same success event.

The empty rank returns the initial state. A zero repetition count still
performs each fallback pivot and its subsequent size pass.
-/

namespace CVPRelease.Greedy

open Spec (Basis Coeff Nearest svpBits)
open CVPBase (LLLState IsSizeReduced)
open LinftySVP.Algorithm (Program)
open CVP.Parameters (Cost HasRate)
open scoped ENNReal

variable {m n : ℕ} (A : Basis m n) (k : ℕ) (S : Program) (T : Cost)

theorem law_eq_program :
    law A k S T = program A k (fun r Q =>
      Decode.kernel S (svpBits Q) (T r (svpBits Q).length) r) := rfl

/-- No branch is discarded. Any list of supported answers of the right
length at each successive query gives a supported state at the cut. -/
theorem replay_supported (x : Tapes n) {d : ℕ} (hd : d ≤ n)
    (h : ∀ i : Fin n, i.val < d → (x i).length = k ∧
      ∀ y ∈ x i, y ∈ (decodedCall S T (n-i.val) (query A x i)).support) :
    replay A x d ∈ (prefixLaw A k S T d).support := by
  induction d with
  | zero => rw [prefixLaw_zero, PMF.mem_support_pure_iff]; rfl
  | succ d ih =>
    let i : Fin n := ⟨d,hd⟩
    have old := ih (Nat.le_of_lt hd) (fun j hj => h j (Nat.lt_succ_of_lt hj))
    rw [mem_prefixLaw_succ A k S T i]
    refine ⟨replay A x d, old, x i, ?_, (replay_succ A x i).symm⟩
    exact (SVPBoost.tapes_support _).mpr (h i (Nat.lt_succ_self d))

/-- A characterization of output support using just the one-call kernels. -/
theorem support_iff (s : LLLState m n) :
    s ∈ (law A k S T).support ↔ ∃ x : Tapes n, replay A x n = s ∧
      ∀ i : Fin n, (x i).length = k ∧
        ∀ y ∈ x i, y ∈ (decodedCall S T (n-i.val) (query A x i)).support := by
  constructor
  · intro hs
    obtain ⟨x, hx, rfl⟩ := (mem_law_iff A k S T s).mp hs
    exact ⟨x, rfl, fun i => tape_support A x i k S T hx⟩
  · rintro ⟨x, rfl, h⟩
    exact replay_supported A k S T x le_rfl (fun i _ => h i)

theorem call_count {x : Tapes n} (hx : x ∈ (history A k S T n).support) :
    (∑ i, (x i).length) = n * k := by
  simp only [fun i => (tape_support A x i k S T hx).1, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- A single original bound controls the current basis, the rectangular
query, its selected vector, the raw C5 update and the result of the pass. -/
theorem path_bounds (hA : LinearIndependent ℚ A.col) {q : ℚ}
    (hold : ∀ a, Projector.squares A a ≤ q) (x : Tapes n) (i : Fin n) :
    let B := (replay A x i.val).basis
    let Q := query A x i
    let z := winner A x i
    (∀ a, Projector.squares B a ≤ q) ∧
    (∀ a, Projector.squares Q a ≤ q) ∧
    CVPBase.Distance.squared Q 0 z ≤ q ∧
    (∀ a, Projector.squares (Pivot.update B i.val z) a ≤ q) ∧
    (∀ a, Projector.squares (replay A x (i.val+1)).basis a ≤ q) := by
  intro B Q z
  have old := replay_squares_bound A x hA hold i.val
  have short := (winner_safe A x i hA).2.trans (old i)
  refine ⟨old, ?_, short, Pivot.squares_bound B i.val z short old,
    replay_squares_bound A x hA hold (i.val+1)⟩
  intro a
  change Projector.squares (Projector.image B i.val) a ≤ q
  rw [Projector.squares_image]
  exact old (Pick.offset i.val a)

/-- The complete output guarantee for every rank, including rank zero.
The witness recovers every actual query, its ordered decoded replies,
and the selected tuple used in the C5 completion. -/
theorem output_spec (hA : LinearIndependent ℚ A.col)
    {s : LLLState m n} (hs : s ∈ (law A k S T).support) :
    s.Represents A ∧ |s.change.det| = 1 ∧ IsSizeReduced s.basis ∧
    (∀ t : Fin m → ℚ, ∀ z : Coeff n,
      Nearest A t (Tiny.push s.change z) ↔ Nearest s.basis t z) ∧
    (∀ q : ℚ, (∀ a, Projector.squares A a ≤ q) → ∀ a, Projector.squares s.basis a ≤ q) ∧
    ∃ x ∈ (history A k S T n).support, replay A x n = s ∧
      ∀ i : Fin n, let Q := query A x i
        0 < n-i.val ∧ LinearIndependent ℚ Q.col ∧ (x i).length = k ∧
        (∀ y ∈ x i, y ∈ (Decode.kernel S (svpBits Q) (T (n-i.val) (svpBits Q).length)
          (n-i.val)).support) ∧
        SVPBoost.Safe Q (SVPBoost.remaining i.isLt) (winner A x i) ∧
        replay A x (i.val+1) =
          FlagStep.accumulate (replay A x i.val) i (Pivot.pivot (winner A x i)) := by
  obtain ⟨x, hx, rfl⟩ := (mem_law_iff A k S T s).mp hs
  have out := replay_output A x hA
  refine ⟨out.represents, out.unimodular, out.sizeReduced, out.nearest, out.squares,
    x, hx, rfl, ?_⟩
  intro i Q
  obtain ⟨pos, full⟩ := query_legal A x i hA
  obtain ⟨len, each⟩ := tape_support A x i k S T hx
  exact ⟨pos, full, len, each, (winner_safe A x i hA).1, replay_succ A x i⟩

variable {S} {ρ : ℝ}

/-- A single solver cost witness, all-path safety and legality, and the
projector success probability for the actual returned-state distribution. -/
theorem release (hs : Spec.ExactSVP S ρ) (hA : LinearIndependent ℚ A.col) :
    let T := Rect.cost hs
    let μ := law A k S T
    HasRate T ρ ∧ μ.support.Finite ∧
      (∀ s ∈ μ.support, Output A s) ∧
      (∀ i : Fin n, ∀ s ∈ (prefixLaw A k S T i.val).support,
        0 < n-i.val ∧ LinearIndependent ℚ (Projector.image s.basis i.val).col) ∧
      1 - (n : ℝ≥0∞) * ((1 : ℝ≥0∞) / 3)^k ≤
        μ.toOuterMeasure {s | Projector.Ready s.basis n} := by
  intro T μ
  exact ⟨Rect.cost_rate hs, law_finite A k S T,
    fun _ h => law_output A k S T hA h, fun i _ h => prefix_legal A i k S T hA h,
    ready_probability A k hs hA⟩

#print axioms program
#print axioms replay
#print axioms law
#print axioms law_eq_program
#print axioms law_finite
#print axioms replay_supported
#print axioms support_iff
#print axioms call_count
#print axioms path_bounds
#print axioms replay_output
#print axioms output_spec
#print axioms prefix_legal
#print axioms batch_executions
#print axioms history_error
#print axioms law_success
#print axioms ready_probability
#print axioms release

end CVPRelease.Greedy
