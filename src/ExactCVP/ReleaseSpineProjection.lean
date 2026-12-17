import ExactCVP.ReleaseSpineSuffix

/-!
# Projection guarantees at every budget

The finite execution, exact threshold tests and identification of each
projection do not need the eventual bound on the padding exponent.
-/

namespace CVPRelease.Spine

open CVP.FlagBasis CVP.Parameters CVP.RankGap
open CVP.ParityMass.Discrete (rank)
open Pick ShortRank

variable {m n : ℕ} {xs : Fin m → ℚ} {v : ℚ} {f : Frame m} {fs : List (Frame m)}

/-- The discarded intervals cover all input columns exactly once. -/
theorem Trace.covers (h : Trace xs n fs) :
    ∀ f, fs.head? = some f → f.start + (fs.map Frame.cut).sum = m := by
  induction h with
  | @last a hc hs =>
    intro f hf
    obtain rfl : a = f := Option.some.inj hf
    simpa only [Frame.finish, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
      using hc.terminal.mp hs
  | @more a b bs _ he _ ih =>
    intro f hf
    obtain rfl : a = f := Option.some.inj hf
    rw [List.map_cons, List.sum_cons, ← Nat.add_assoc]
    exact (congrArg (· + _) he.start.symm).trans (ih b rfl)

theorem plan_covers (hm : m ≤ n) (hx : ∀ j, 0 ≤ xs j) (hv : 0 < v) :
    ((plan xs v n).map Frame.cut).sum = m := by
  have h := (plan_trace hm hx hv).covers _ (head_plan ..)
  exact (Nat.zero_add _).symm.trans h

/-- Equality passes the local rational test. If any entry remains, it is
strictly above the threshold. No monotonicity of the array is assumed. -/
theorem Context.cut_spec (h : Context xs n f) (hx : ∀ j, 0 ≤ xs j) :
    let bound := 4 * rSq f.variance n f.result.index
    (∀ j : Fin f.cols, j.val < f.cut → f.data xs j ≤ bound) ∧
    ∀ ht : f.cut < f.cols, bound < f.data xs ⟨f.cut, ht⟩ := by
  let z := rSq f.variance n f.result.index
  have hs : (f.variance : ℝ) = (Real.sqrt f.variance) ^ 2 :=
    (Real.sq_sqrt (Rat.cast_nonneg.mpr h.positive.le)).symm
  have hz : 0 ≤ z := (Rat.cast_nonneg (K := ℝ)).mp
    ((cast_rSq hs n f.result.index).symm ▸ sq_nonneg _)
  have he : (scan (f.data xs) 1 z).val = f.cut := by
    unfold z Frame.cut
    rw [h.computed]
    rfl
  rw [scan_eq_shortPrefix (f.data xs) 1 z (fun j => hx (offset f.start j)) hz,
    shortPrefix, squaredPrefix_eq_iff] at he
  norm_num at he
  exact he.2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : AddSubgroup E) (B : (Fin m → ℝ) →ₗ[ℝ] E)

/-- At every budget, both ends of every call have exact projected data.
The rank and the dyadic mass estimate are for the cumulative image.
This includes the unique frame at `m = n = 0`. -/
theorem projection_at (hm : m ≤ n) (hB : Function.Injective B)
    (hL : (L : Set E) = lattice B) (hHKZ : TwoHKZ L B)
    (hx : ∀ j, (xs j : ℝ) = gsSquared B j) (hv : 0 < v) (hf : f ∈ plan xs v n) :
    let s := Real.sqrt f.variance
    let P := f.image L B
    Context xs n f ∧ Next.SuffixSpec L B xs f.start ∧ Next.SuffixSpec L B xs f.finish ∧
    projectedGroup (f.source L B) (flag (f.basis B) f.cut) = P ∧
    f.cut = k (f.basis B) (r s n f.result.index) ∧
    rank (f.source L B) = f.cols ∧ rank P = f.remaining ∧ DiscreteTopology P ∧
    FiniteMass (P : Set E) (w s n f.result.index) ∧
    mass (P : Set E) (w s n f.result.index) ≤
      (2 : ℝ) ^ (2 + 7 * ell n * (n / ell n ^ 3)) := by
  have hc := (plan_trace hm (lengths_nonneg xs B hx) hv).context f hf
  have he := Next.suffix_spec L B xs hB hL hHKZ hx f.start
  have ht := Next.suffix_spec L B xs hB hL hHKZ hx f.finish
  have hi := f.image_eq L B hB hc.bounded
  obtain ⟨hin, hout⟩ := f.ranks L B hB hL hc.bounded
  obtain ⟨hcut, hdisc, _, hfin, hmass, _⟩ :=
    Next.chosen_projection (f.source L B) (f.basis B) (f.data xs) f.variance
      he.injective he.lattice_eq he.reduced hc.budget hc.positive he.exact_data
  dsimp only
  refine ⟨hc, he, ht, hi, ?_, hin, hout, ?_⟩
  · rw [Frame.cut, hc.computed]
    exact hcut
  · rw [← hi, Frame.cut, hc.computed]
    exact ⟨hdisc, hfin, hmass⟩

end CVPRelease.Spine
