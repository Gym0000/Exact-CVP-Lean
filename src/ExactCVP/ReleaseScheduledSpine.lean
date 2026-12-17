import ExactCVP.ReleaseRegime
import ExactCVP.ReleaseSpine

/-!
# Finite geometry for the actual integer branch

Specialize the arguments of Spine.eventually_frame and Spine.eventually_spine
to a single accepted rank. No threshold from a proof occurs in the plan.
-/
namespace CVPRelease.Spine
open CVP.FlagBasis CVP.GaussianMass CVP.Parameters CVP.RankGap
open CVP.ParityMass.Discrete (rank)
open Pick ShortRank

variable {m n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {c : Schedule} (L : AddSubgroup E)
    (B : (Fin m → ℝ) →ₗ[ℝ] E) (xs : Fin m → ℚ)

theorem scheduled_frame (ok : Regime.Valid c n)
    (f : Frame m) (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hx : ∀ j, (xs j : ℝ) = gsSquared B j)
    (hc : Context xs n f) : FrameSpec L B xs n f := by
  obtain ⟨a,v,z⟩ := f
  have hz : z = Next.step (suffixData xs a) v n := hc.computed
  subst z
  let f := call xs a v n
  have hentry := Next.suffix_spec L B xs hB hL hHKZ hx f.start
  have hout := Next.suffix_spec L B xs hB hL hHKZ hx f.finish
  have him := f.image_eq L B hB hc.bounded
  obtain ⟨hin,hrank⟩ := f.ranks L B hB hL hc.bounded
  have hn : 0 < n := (by decide : 0 < 4).trans_le ok.rank
  obtain ⟨hp, hsuf, hstop, hfull, hadv⟩ := Next.step_spec (f.source L B) (f.basis B)
    (f.data xs) v hentry.injective hentry.lattice_eq hentry.reduced hc.budget hn
      hc.positive hentry.exact_data
  change FrameSpec L B xs n f
  refine ⟨hc,hentry,hp,hsuf,hout,him,hin,hrank,hstop,?_,?_,?_⟩
  · intro h
    rw [← him]
    exact hfull (hstop.mp (hc.terminal.mpr h))
  · rw [← him]
    exact fun _ hj => ok.light hj hp.mass_le
  · intro ht
    obtain ⟨u,hu,succ,scale,prog⟩ := hadv ht
    have he : f.result.variance = some u := hu
    refine ⟨u,⟨he,succ,scale,prog,?_⟩,fun y hy => Option.some.inj (hy.returned.symm.trans he)⟩
    rw [← him]
    exact fun _ hj => ok.light hj scale.mass_le

theorem scheduled (sSq : ℚ) (admitRank : Regime.main c n = true)
    (hm : m ≤ n) (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hx : ∀ j, (xs j : ℝ) = gsSquared B j)
    (hv : 0 < sSq) : Spec L B xs sSq n := by
  have hnonneg := lengths_nonneg xs B hx
  have ht := plan_trace hm hnonneg hv
  have hs : ∀ f ∈ plan xs sSq n, FrameSpec L B xs n f :=
    fun f hf => scheduled_frame L B xs (Regime.runs_iff.mp admitRank) f hB hL hHKZ hx (ht.context f hf)
  refine ⟨length_plan ..,fun _ hf => plan_stable hm hnonneg hv hf,ht,hs,
    ht.links hB hs,ht.prefix_eq hB hs (head_plan ..),ht.rank_descent L B hB hL,
    fun _ hf hproper => ht.unique_successor hB hs hf hproper,?_,?_⟩
  · obtain ⟨f,hf,hfinish,hzero,hnone⟩ := ht.terminal
    have h := hs f (List.mem_of_getLast? hf)
    exact ⟨f,hf,hfinish,hzero,hnone,h.image_rank.trans hzero,h.terminal hfinish⟩
  · intro d hd
    obtain ⟨hbase,hall⟩ := rank_saving L B hm hB hL hHKZ hx hv d hd
    exact ⟨hbase,hall,tail_rank_saving hm hB hL hHKZ hx hv d hd⟩

end CVPRelease.Spine
