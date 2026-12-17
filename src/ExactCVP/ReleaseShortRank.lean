import CVP.GaussianGrowth
import CVP.ParityMassDiscrete
import CVP.FlagBasis
import Mathlib
import ExactCVP.ReleaseShortRankProjection

/-!
# Rank saving at the short Gram–Schmidt prefix

`rank_saving` applies to any subspace containing the closed lattice ball.
`flag_rank_saving` and `gsPrefix_rank_saving` specialize it to a supplied
maximal prefix and to the computed cut. The bound `n` can exceed the number
of columns in the current lattice. For exact squared input data,
`shortPrefix_spec` gives the guarantees directly for the executable program.
-/

noncomputable section
namespace CVPRelease.ShortRank

open CVP.FlagBasis CVP.GaussianMass CVP.RankGap InnerProductSpace
open CVP.ParityMass.Discrete (rank log_doubling)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : AddSubgroup E) {n m k d : ℕ} {s : ℝ}
    (B : (Fin m → ℝ) →ₗ[ℝ] E)

/-- In ranks below four the parity bound forces `d = 0`. In particular
the rank saving extends to the empty basis. -/
theorem slice_rank_saving [DiscreteTopology L] (S : Submodule ℝ E)
    (hr : rank L ≤ n) (hs : 0 < s)
    (hball : ∀ x ∈ L, ‖x‖ ≤ (n : ℝ) * s → x ∈ S)
    (h : 16 * (d : ℝ) ≤ logRatio L s) : 16 * d ≤ rank (slice L S) := by
  by_cases hn : 4 ≤ n
  · apply le_rank_slice L S hr hn hs hball
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  · have hd : 16 * d ≤ rank L := by exact_mod_cast h.trans (log_doubling L hs).2
    omega

/-- The loss of rank is at least `16*d` on the actual image of projection. -/
theorem projected_rank_saving [DiscreteTopology L] (S : Submodule ℝ E)
    (hr : rank L ≤ n) (hs : 0 < s)
    (hball : ∀ x ∈ L, ‖x‖ ≤ (n : ℝ) * s → x ∈ S)
    (h : 16 * (d : ℝ) ≤ logRatio L s) :
    rank (projectedGroup L S) + 16 * d ≤ rank L :=
  (Nat.add_le_add_left (slice_rank_saving L S hr hs hball h) _).trans_eq
    (rank_projected_add_rank_slice L S)

/-- A supplied longest prefix of an ordered factor-two HKZ basis saves
the full `16*d` dimensions, also for a lattice of rank smaller than `n`. -/
theorem flag_rank_saving (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hm : m ≤ n) (hs : 0 < s)
    (h : 16 * (d : ℝ) ≤ logRatio L s)
    (hk : IsGreatest {j : ℕ | j ≤ m ∧ ∀ i : Fin m, i.val < j →
      ‖gramSchmidt ℝ (column B) i‖ ≤ 2 * (n : ℝ) * s} k) :
    16 * d ≤ k := by
  let _ := discrete_of_basis L B hB hL
  rw [← rank_slice_flag L B hB hL hk.1.1]
  apply slice_rank_saving L _ ((rank_of_basis L B hB hL).trans_le hm) hs _ h
  apply flag_contains_ball L B hB hL hHKZ (by positivity)
  simpa only [mul_assoc] using hk

/-- The actual squared-length scan supplies the required maximal prefix. -/
theorem gsPrefix_rank_saving (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hm : m ≤ n) (hs : 0 < s)
    (h : 16 * (d : ℝ) ≤ logRatio L s) :
    16 * d ≤ (gsPrefix B ((n : ℝ) * s)).val := by
  apply flag_rank_saving L B hB hL hHKZ hm hs h
  simpa only [mul_assoc] using gsPrefix_greatest B (by positivity : 0 ≤ (n : ℝ) * s)

/-- Complete projection statement for the computed flag. The output lattice
is discrete, of exact suffix rank, and the discarded flag contains the ball. -/
theorem gsPrefix_projection (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hm : m ≤ n) (hs : 0 < s)
    (h : 16 * (d : ℝ) ≤ logRatio L s) :
    let k := (gsPrefix B ((n : ℝ) * s)).val
    let S := flag B k
    (∀ x ∈ L, ‖x‖ ≤ (n : ℝ) * s → x ∈ S) ∧
      16 * d ≤ k ∧ Module.finrank ℝ S = k ∧
      DiscreteTopology (projectedGroup L S) ∧
      rank (projectedGroup L S) = m - k ∧ m - k ≤ n - 16 * d := by
  let _ := discrete_of_basis L B hB hL
  have hk := Nat.le_of_lt_succ (gsPrefix B ((n : ℝ) * s)).isLt
  have hsave := gsPrefix_rank_saving L B hB hL hHKZ hm hs h
  exact ⟨gsPrefix_contains_ball L B hB hL hHKZ (by positivity), hsave, finrank_flag B hB hk,
    projected_flag_discrete L B hB hL _, rank_projected_flag L B hB hL hk,
    tsub_le_tsub hm hsave⟩

/-- End-to-end guarantee for the executable scan. The representation map
preserves order and arithmetic, and the data specify the squared lengths
and scale. Both the prefix and the rank bound refer to the returned index. -/
theorem shortPrefix_spec {α : Type*} [Semiring α] [LinearOrder α]
    (f : α →+* ℝ) (hf : StrictMono f) (q : Fin m → α) (sSq : α)
    (hq : ∀ i, f (q i) = gsSquared B i) (hsq : f sSq = s ^ 2)
    (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hm : m ≤ n) (hs : 0 < s)
    (h : 16 * (d : ℝ) ≤ logRatio L s) :
    let k := (shortPrefix q n sSq).val
    IsGreatest {j : ℕ | j ≤ m ∧ ∀ i : Fin m, i.val < j →
      ‖gramSchmidt ℝ (column B) i‖ ≤ 2 * (n : ℝ) * s} k ∧
      (∀ x ∈ L, ‖x‖ ≤ (n : ℝ) * s → x ∈ flag B k) ∧
      16 * d ≤ k ∧ rank (projectedGroup L (flag B k)) ≤ n - 16 * d := by
  rw [shortPrefix_eq_gsPrefix B f hf q n sSq hq hsq]
  obtain ⟨hball, hsave, _, _, heq, hle⟩ := gsPrefix_projection L B hB hL hHKZ hm hs h
  refine ⟨?_, hball, hsave, heq.trans_le hle⟩
  simpa only [mul_assoc] using gsPrefix_greatest B (by positivity : 0 ≤ (n : ℝ) * s)

end CVPRelease.ShortRank
