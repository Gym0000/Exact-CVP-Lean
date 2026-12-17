import ExactCVP.ReleaseNextMass
import ExactCVP.ReleaseNextSuffix

/-!
# One exact step on a basis with at most the original number of columns

`step` computes only with natural numbers and rationals. Its specification
identifies the geometric cut, the projected basis, and the successor
variance. A full cut returns no variance and leaves just the origin.
-/

namespace CVPRelease.Next

open CVP.FlagBasis CVP.GaussianMass CVP.Parameters CVP.RankGap
open CVP.ParityMass.Discrete (rank)
open Pick ShortRank

/-- The selected positive window, the number of discarded columns and
the optional variance for the next search. At budget zero the index is zero. -/
structure Result (m : ℕ) where
  index : ℕ
  cut : Fin (m + 1)
  variance : Option ℚ

/-- Use the same minimizing index for the cut and the variance update. -/
def step {m : ℕ} (xs : Fin m → ℚ) (sSq : ℚ) (n : ℕ) : Result m :=
  let i := choose xs sSq n
  let t := lowerCut xs sSq n i
  ⟨i, t, afterCut xs sSq n i t.val⟩

variable {m n i t d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : AddSubgroup E) (B : (Fin m → ℝ) →ₗ[ℝ] E)
    (xs : Fin m → ℚ) (sSq : ℚ)

/-- These are the basis and data conditions needed to iterate on the image.
They also hold when the suffix is empty. -/
structure SuffixSpec (t : ℕ) : Prop where
  injective : Function.Injective (suffix B t)
  lattice_eq : (projectedGroup L (flag B t) : Set E) = lattice (suffix B t)
  reduced : TwoHKZ (projectedGroup L (flag B t)) (suffix B t)
  exact_data : ∀ a, (suffixData xs t a : ℝ) = gsSquared (suffix B t) a

theorem suffix_spec (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hx : ∀ a, (xs a : ℝ) = gsSquared B a) (t : ℕ) :
    SuffixSpec L B xs t :=
  ⟨suffix_injective B hB t, lattice_suffix L B hL t,
    suffix_twoHKZ L B hB hHKZ t, suffixData_exact B xs hx t⟩

/-- The next nonempty lower cut strictly decreases the integral rank of
the actual projected group. The current cut itself may have length zero. -/
theorem SuffixSpec.rank_drop {L : AddSubgroup E} {B : (Fin m → ℝ) →ₗ[ℝ] E}
    {xs : Fin m → ℚ} {s : ℝ} {v : ℚ} {ht : t < m}
    (H : SuffixSpec L B xs t) (hv : SuccessorSpec xs B s n i ⟨t, ht⟩ v) :
    let P := projectedGroup L (flag B t)
    let ys := suffixData xs t
    let u := (lowerCut ys v n (choose ys v n)).val
    rank (projectedGroup P (flag (suffix B t) u)) < rank P := by
  intro P ys u
  let _ : DiscreteTopology P := discrete_of_basis P _ H.injective H.lattice_eq
  have hu : u ≤ m - t := Nat.le_of_lt_succ (lowerCut ys v n (choose ys v n)).isLt
  rw [rank_projected_flag P _ H.injective H.lattice_eq hu,
    rank_of_basis P _ H.injective H.lattice_eq]
  exact hv.decreases

/-- Full correctness at every positive budget. The strict inequality is
in the original column numbering, for the very variance returned by `step`. -/
theorem step_spec (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hm : m ≤ n) (hn : 0 < n) (hs : 0 < sSq)
    (hx : ∀ a, (xs a : ℝ) = gsSquared B a) :
    let s := Real.sqrt sSq
    let z := step xs sSq n
    let i := z.index
    let t := z.cut.val
    let P := projectedGroup L (flag B t)
    ProjectionSpec L B s n i t ∧ SuffixSpec L B xs t ∧
      (z.variance = none ↔ t = m) ∧
      (t = m → P = ⊥ ∧ ∀ u : ℝ, FiniteMass (P : Set E) u ∧ mass (P : Set E) u = 1) ∧
      ∀ ht : t < m, ∃ v : ℚ, z.variance = some v ∧
        SuccessorSpec xs B s n i ⟨t, ht⟩ v ∧ ScaleSpec L B s n i ⟨t, ht⟩ (Real.sqrt v) ∧
        t < k B (r (Real.sqrt v) n (choose (suffixData xs t) v n)) := by
  intro s z i t P
  obtain ⟨hw, he, hstop, hnext⟩ := Pick.choose_step xs sSq B hm hn hs hx
  have hp : 0 < s := Real.sqrt_pos.mpr (Rat.cast_pos.mpr hs)
  have H : ProjectionSpec L B s n i t := projection_spec L B hB hL hHKZ hm hn hp hw he
  refine ⟨H, suffix_spec L B xs hB hL hHKZ hx t, hstop, ?_, fun ht => ?_⟩
  · intro hfull
    have hP : P = ⊥ := by
      unfold P
      rw [hfull]
      exact FlagWindow.projectedGroup_full L B hB hL
    refine ⟨hP, fun u => ?_⟩
    have hk : k B (r s n i) = m := H.cut_eq.symm.trans hfull
    unfold P
    rw [H.cut_eq]
    exact (FlagWindow.gsPrefix_full L B hB hL (r_pos hp n i).le (r_le_upper hn hp i)
      hk u).2.2.2
  · obtain ⟨v, hv, hsucc, hprogress⟩ := hnext ht
    exact ⟨v, hv, hsucc, scale_spec hB hL hHKZ hm H ht hsucc, hprogress⟩

/-- Rank and mass of the selected projection for all `m ≤ n`. At budget
zero there is no positive window index, but the cut is full and the mass
is one. The bound on the removed rank still holds in this case. -/
theorem chosen_projection (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hm : m ≤ n) (hs : 0 < sSq)
    (hx : ∀ a, (xs a : ℝ) = gsSquared B a) :
    let s := Real.sqrt sSq
    let i := choose xs sSq n
    let t := (lowerCut xs sSq n i).val
    let S := flag B t
    let P := projectedGroup L S
    t = k B (r s n i) ∧ DiscreteTopology P ∧ rank P = m - t ∧
      FiniteMass (P : Set E) (w s n i) ∧
      mass (P : Set E) (w s n i) ≤ (2 : ℝ) ^ (2 + 7 * ell n * (n / ell n ^ 3)) ∧
      ∀ d : ℕ, 16 * (d : ℝ) ≤ logRatio L s →
        16 * d ≤ k B ((n : ℝ) * s) ∧ 16 * d ≤ t ∧ rank P + 16 * d ≤ m := by
  intro s i t S P
  by_cases hn : 0 < n
  · have H := (step_spec L B xs sSq hB hL hHKZ hm hn hs hx).1
    exact ⟨H.cut_eq, H.discrete, H.rank_eq, H.finite, H.mass_le, H.initial⟩
  have hp : 0 < s := Real.sqrt_pos.mpr (Rat.cast_pos.mpr hs)
  have ht : t ≤ m := Nat.le_of_lt_succ (lowerCut xs sSq n i).isLt
  have hk : k B (r s n i) = m := le_antisymm (k_le B _) (by omega)
  have he : t = k B (r s n i) := by omega
  let _ := discrete_of_basis L B hB hL
  have hP : rank P = m - t := rank_projected_flag L B hB hL ht
  have hone : FiniteMass (P : Set E) (w s n i) ∧ mass (P : Set E) (w s n i) = 1 := by
    unfold P S
    rw [he]
    exact (FlagWindow.gsPrefix_full L B hB hL (r_pos hp n i).le le_rfl hk (w s n i)).2.2.2
  refine ⟨he, projected_flag_discrete L B hB hL t, hP, hone.1,
    hone.2.trans_le (one_le_pow₀ (by norm_num)), fun d hd => ?_⟩
  have hbase : 16 * d ≤ k B ((n : ℝ) * s) := gsPrefix_rank_saving L B hB hL hHKZ hm hp hd
  have := hbase.trans (k_le B _)
  exact ⟨hbase, by omega, by omega⟩

/-- Initial calls only need the lower side of the admissible width
interval for their own reduction. This applies to any choice of `d`,
in particular to each of `hot`, `labels` and `cold` at the original rank. -/
theorem initial_step (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hm : m ≤ n) (hs : 0 < sSq)
    (hx : ∀ a, (xs a : ℝ) = gsSquared B a)
    (hd : 16 * (d : ℝ) ≤ logRatio L (Real.sqrt sSq)) :
    let t := (step xs sSq n).cut.val
    let P := projectedGroup L (flag B t)
    15 * d ≤ k B ((n : ℝ) * Real.sqrt sSq) ∧ 16 * d ≤ t ∧ rank P + 16 * d ≤ m := by
  obtain ⟨_, _, _, _, _, H⟩ := chosen_projection L B xs sSq hB hL hHKZ hm hs hx
  obtain ⟨hbase, hcut, hsave⟩ := H d hd
  exact ⟨by omega, hcut, hsave⟩

/-- An empty array is terminal even when the original budget is zero. -/
theorem empty_step (ys : Fin 0 → ℚ) (v : ℚ) (n : ℕ) :
    (step ys v n).cut.val = 0 ∧ (step ys v n).variance = none := by
  have ht : (step ys v n).cut.val = 0 := Nat.eq_zero_of_le_zero
    (Nat.le_of_lt_succ (step ys v n).cut.isLt)
  exact ⟨ht, (afterCut_none_iff ys v n (step ys v n).index (step ys v n).cut.val).mpr
    (Nat.zero_le _)⟩

end CVPRelease.Next
