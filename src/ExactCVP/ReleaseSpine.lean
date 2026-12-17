import ExactCVP.ReleaseNext
import ExactCVP.ReleaseSpineChain
import ExactCVP.ReleaseSpineBits

/-!
# The finite projection spine

* `plan xs sSq n` computes a list of frames using only rational and natural
  arithmetic. `plan_trace` and `plan_stable` prove completeness and fuel
  independence, including at budget zero.
* `projection_at` gives both exact suffixes, actual ranks and the dyadic
  mass estimate at every budget. `plan_covers` sums the local cuts.
* `eventually_spine` interprets that list on a TwoHKZ basis. Its threshold
  precedes all choices of current rank, ambient space, data and depth.
  `FrameSpec` describes each projection and `Link` the transition to the
  actual next record. The first projection may leave the rank unchanged.
* `rank_saving` and `tail_rank_saving` propagate the single initial
  log-ratio hypothesis to all images and all later inputs at every budget.
* `plan_bits` bounds each stored variance and every candidate squared scale
  in terms of the original input bit bound, rank and budget.
-/

namespace CVPRelease.Spine

open CVP.FlagBasis CVP.GaussianMass CVP.Parameters CVP.RankGap Filter
open CVP.ParityMass.Discrete (rank)
open Pick ShortRank

universe u

variable {m n : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : AddSubgroup E) (B : (Fin m → ℝ) →ₗ[ℝ] E)
    (xs : Fin m → ℚ) (sSq : ℚ)

/-- End-to-end guarantees on the actual program output, with no choice
of sequence or per-depth change of variance. -/
structure Spec (n : ℕ) : Prop where
  length : 0 < (plan xs sSq n).length ∧ (plan xs sSq n).length ≤ m + 1
  stable : ∀ fuel ≥ m + 1, run xs n fuel 0 sSq = plan xs sSq n
  trace : Trace xs n (plan xs sSq n)
  frame : ∀ f ∈ plan xs sSq n, FrameSpec L B xs n f
  links : (plan xs sSq n).IsChain (Link L B xs n)
  cumulative : ∀ f ∈ plan xs sSq n,
    f.finish = k B (r (Real.sqrt f.variance) n f.result.index)
  descent : (plan xs sSq n).Pairwise
    (fun f g => rank (g.image L B) < rank (f.image L B))
  successor : ∀ f ∈ plan xs sSq n, f.finish < m →
    ∃! g, (∃ pre post, plan xs sSq n = pre ++ f :: g :: post) ∧ Link L B xs n f g
  terminal : ∃ f, (plan xs sSq n).getLast? = some f ∧ f.finish = m ∧
    f.remaining = 0 ∧ f.result.variance = none ∧ rank (f.image L B) = 0 ∧
    f.image L B = ⊥ ∧ ∀ s : ℝ, FiniteMass (f.image L B : Set E) s ∧
      mass (f.image L B : Set E) s = 1
  saving : ∀ d : ℕ, 16 * (d : ℝ) ≤ logRatio L (Real.sqrt sSq) →
    16 * d ≤ k B ((n : ℝ) * Real.sqrt sSq) ∧
    (∀ f ∈ plan xs sSq n, 16 * d ≤ f.finish ∧ rank (f.image L B) + 16 * d ≤ m) ∧
    ∀ g ∈ (plan xs sSq n).tail, 16 * d ≤ g.start ∧ rank (g.source L B) + 16 * d ≤ m

/-- One threshold for the entire spine, even when the initial rank is
strictly smaller than the original budget. The conditional saving in
`Spec.saving` requires only the lower log-ratio bound at the input. -/
theorem eventually_spine :
    ∀ᶠ n in atTop, ∀ {m : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (L : AddSubgroup E) (B : (Fin m → ℝ) →ₗ[ℝ] E)
      (xs : Fin m → ℚ) (sSq : ℚ),
      m ≤ n → Function.Injective B → (L : Set E) = lattice B → TwoHKZ L B →
      (∀ j, (xs j : ℝ) = gsSquared B j) → 0 < sSq → Spec L B xs sSq n := by
  filter_upwards [eventually_frame.{u}] with n hstep
  intro m E _ _ _ L B xs sSq hm hB hL hHKZ hx hv
  have hnonneg := lengths_nonneg xs B hx
  have ht := plan_trace hm hnonneg hv
  have hs : ∀ f ∈ plan xs sSq n, FrameSpec L B xs n f :=
    fun f hf => hstep L B xs f hB hL hHKZ hx (ht.context f hf)
  refine ⟨length_plan .., fun _ hf => plan_stable hm hnonneg hv hf, ht, hs,
    ht.links hB hs, ht.prefix_eq hB hs (head_plan ..), ht.rank_descent L B hB hL,
    fun _ hf hproper => ht.unique_successor hB hs hf hproper, ?_, ?_⟩
  · obtain ⟨f, hf, hfinish, hzero, hnone⟩ := ht.terminal
    have h := hs f (List.mem_of_getLast? hf)
    exact ⟨f, hf, hfinish, hzero, hnone, h.image_rank.trans hzero, h.terminal hfinish⟩
  · intro d hd
    obtain ⟨hbase, hall⟩ := rank_saving L B hm hB hL hHKZ hx hv d hd
    exact ⟨hbase, hall, tail_rank_saving hm hB hL hHKZ hx hv d hd⟩

variable {L B xs sSq}

/-- On every call after the first, both the input mass bound at its
actual variance and strict loss of integral rank hold. -/
theorem Spec.tail (h : Spec L B xs sSq n) {g : Frame m} (hg : g ∈ (plan xs sSq n).tail) :
    0 < g.cut ∧ rank (g.image L B) < rank (g.source L B) ∧
    FiniteMass (g.source L B : Set E) (Real.sqrt g.variance) ∧
    ∀ J ≤ maxDepth n, 4 * 4 ^ J * mass (g.source L B : Set E) (Real.sqrt g.variance) ≤
      (2 : ℝ) ^ padding n := by
  obtain ⟨f, hf, hfg⟩ := predecessor h.links hg
  refine ⟨hfg.follows.removes, ?_, ?_, hfg.light⟩
  · rw [hfg.group_eq]
    exact hfg.rank_drop
  · rw [hfg.group_eq, ← (h.frame f hf).image_eq]
    exact hfg.advance.scale.finite

/-- A width admissible for the hot reduction suffices for the three
scheduled reductions, with the original budget throughout. -/
theorem Spec.scheduled (h : Spec L B xs sSq n) (c : Schedule)
    (hwidth : 16 * (hot c n : ℝ) ≤ logRatio L (Real.sqrt sSq))
    {d : ℕ} (hd : d = hot c n ∨ d = labels c n ∨ d = cold c n) :
    16 * d ≤ k B ((n : ℝ) * Real.sqrt sSq) ∧
      (∀ f ∈ plan xs sSq n, rank (f.image L B) + 16 * d ≤ m) ∧
      ∀ g ∈ (plan xs sSq n).tail, rank (g.source L B) + 16 * d ≤ m := by
  have hle : d ≤ hot c n := by
    have hl : labels c n ≤ hot c n := Nat.div_le_self _ _
    have hc : cold c n ≤ labels c n := Nat.div_le_self _ _
    rcases hd with rfl | rfl | rfl
    · exact le_rfl
    · exact hl
    · exact hc.trans hl
  obtain ⟨hbase, him, hsrc⟩ := h.saving d
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (by norm_num : (0 : ℝ) ≤ 16)).trans hwidth)
  exact ⟨hbase, fun f hf => (him f hf).2, fun g hg => (hsrc g hg).2⟩

end CVPRelease.Spine
