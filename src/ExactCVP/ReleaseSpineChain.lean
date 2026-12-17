import ExactCVP.ReleaseSpineGeometry

/-!
# From local geometry to the original flag

The next lower radius dominates the preceding upper radius. In particular
all columns already removed still pass, and the cumulative cut is exactly
the GS prefix of the original basis at the current lower radius.
-/

namespace CVPRelease.Spine

open CVP.FlagBasis CVP.GaussianMass CVP.Parameters CVP.RankGap
open CVP.ParityMass.Discrete (rank)
open Pick ShortRank

variable {m n : ℕ} {f g : Frame m} {xs : Fin m → ℚ} {v : ℚ} {fs : List (Frame m)}

/-- Adjacent frames with the same predecessor are determined by the
computed variance, the cumulative cut and the unchanged budget. -/
theorem Follows.unique {g' : Frame m} (h : Follows f g) (h' : Follows f g')
    (hc : Context xs n g) (hc' : Context xs n g') : g = g' := by
  have hv := Option.some.inj (h.variance.symm.trans h'.variance)
  exact hc.eq_call.trans (by rw [h.start, hv, ← h'.start]; exact hc'.eq_call.symm)

/-- A member of the tail has a predecessor in the given chain. -/
theorem predecessor {R : Frame m → Frame m → Prop} (h : fs.IsChain R)
    (hg : g ∈ fs.tail) : ∃ f ∈ fs, R f g := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
  rw [List.getElem_tail]
  rw [List.length_tail] at hi
  have hi' : i + 1 < fs.length := by omega
  exact ⟨fs[i], List.getElem_mem _, h.getElem i hi'⟩

/-- Induction along actual edges, with membership available at both ends. -/
theorem Trace.propagate (h : Trace xs n fs) (p : Frame m → Prop)
    (hinit : ∀ f, fs.head? = some f → p f)
    (hstep : ∀ f ∈ fs, ∀ g ∈ fs, Follows f g → p f → p g) :
    ∀ f ∈ fs, p f := by
  have hchain : fs.IsChain (fun f g => f ∈ fs ∧ g ∈ fs ∧ Follows f g) := by
    refine List.isChain_iff_getElem.mpr fun i hi => ?_
    exact ⟨List.getElem_mem _, List.getElem_mem _, h.chain.getElem i hi⟩
  exact hchain.induction p fs (fun _ _ he => hstep _ he.1 _ he.2.1 he.2.2)
    (fun hne => hinit _ (List.head?_eq_some_head hne))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L : AddSubgroup E} {B : (Fin m → ℝ) →ₗ[ℝ] E}

/-- Local cuts can be added when the discarded prefix passes at the
current lower radius. -/
theorem FrameSpec.cumulative (h : FrameSpec L B xs n f)
    (ha : f.start ≤ k B (r (Real.sqrt f.variance) n f.result.index)) :
    f.finish = k B (r (Real.sqrt f.variance) n f.result.index) := by
  rw [k_eq_add_suffix B (r_pos h.projection.positive n f.result.index).le ha]
  exact congrArg (f.start + ·) h.projection.cut_eq

/-- The old upper endpoint is covered by the next lower test. -/
theorem Link.separated (h : Link L B xs n f g) (hf : FrameSpec L B xs n f)
    (hg : FrameSpec L B xs n g) :
    upper (Real.sqrt f.variance) n f.result.index ≤
      r (Real.sqrt g.variance) n g.result.index := by
  have hn : 0 < n := (Nat.zero_le _).trans_lt (h.proper.trans_le hf.context.budget)
  rw [h.advance.successor.root]
  exact upper_le_next_r hn hf.projection.positive _ _ hg.projection.window.index_pos

/-- Every pair of adjacent records, interpreted on their actual suffixes. -/
theorem Trace.links (h : Trace xs n fs) (hB : Function.Injective B)
    (hs : ∀ f ∈ fs, FrameSpec L B xs n f) : fs.IsChain (Link L B xs n) := by
  refine List.isChain_iff_getElem.mpr fun i hi => ?_
  exact (hs _ (List.getElem_mem _)).link (hs _ (List.getElem_mem _)) hB (h.chain.getElem i hi)

/-- The prefix equality holds throughout the list, even when the first
prefix is empty or a column is exactly at the cutoff. -/
theorem Trace.prefix_eq (h : Trace xs n fs) (hB : Function.Injective B)
    (hs : ∀ f ∈ fs, FrameSpec L B xs n f) (hfirst : fs.head? = some (call xs 0 v n)) :
    ∀ f ∈ fs, f.finish = k B (r (Real.sqrt f.variance) n f.result.index) := by
  refine h.propagate _ (fun f hf => ?_) (fun f hf g hg he ih => ?_)
  · have hm := List.mem_of_mem_head? (show f ∈ fs.head? from hf)
    apply (hs f hm).cumulative
    rw [Option.some.inj (hf.symm.trans hfirst)]
    exact Nat.zero_le _
  · have hfg := (hs f hf).link (hs g hg) hB he
    have hn : 0 < n := (Nat.zero_le _).trans_lt (hfg.proper.trans_le (hs f hf).context.budget)
    have hp := (hs f hf).projection.positive
    have hr := (r_pos hp n f.result.index).le
    have hle := (r_le_upper hn hp _).trans (hfg.separated (hs f hf) (hs g hg))
    apply (hs g hg).cumulative
    exact (he.start.trans ih).trans_le (k_mono B hr (hr.trans hle) hle)

/-- At a proper cut there is exactly one next record, present immediately
after the given record, with its full depth-uniform geometric certificate. -/
theorem Trace.unique_successor (h : Trace xs n fs) (hB : Function.Injective B)
    (hs : ∀ f ∈ fs, FrameSpec L B xs n f) (hf : f ∈ fs) (ht : f.finish < m) :
    ∃! g, (∃ pre post, fs = pre ++ f :: g :: post) ∧ Link L B xs n f g := by
  obtain ⟨pre, g, post, heq, he⟩ := h.successor hf ht
  have hg : g ∈ fs := by rw [heq]; simp
  refine ⟨g, ⟨⟨pre, post, heq⟩, (hs f hf).link (hs g hg) hB he⟩, ?_⟩
  rintro y ⟨⟨a, b, hy⟩, hlink⟩
  have hym : y ∈ fs := by rw [hy]; simp
  exact hlink.follows.unique he (h.context _ hym) (h.context _ hg)

/-- The initial saving applies to the incoming rank of every subsequent
call as well. It needs no fresh log-ratio hypothesis on a projected lattice. -/
theorem tail_rank_saving (hm : m ≤ n) (hB : Function.Injective B)
    (hL : (L : Set E) = lattice B) (hHKZ : TwoHKZ L B)
    (hx : ∀ j, (xs j : ℝ) = gsSquared B j) (hv : 0 < v)
    (d : ℕ) (hd : 16 * (d : ℝ) ≤ logRatio L (Real.sqrt v)) :
    ∀ g ∈ (plan xs v n).tail, 16 * d ≤ g.start ∧ rank (g.source L B) + 16 * d ≤ m := by
  intro g hg
  have h := plan_trace hm (lengths_nonneg xs B hx) hv
  obtain ⟨f, hf, he⟩ := predecessor h.chain hg
  rw [he.start, he.source_eq L B]
  exact (rank_saving L B hm hB hL hHKZ hx hv d hd).2 f hf

end CVPRelease.Spine
