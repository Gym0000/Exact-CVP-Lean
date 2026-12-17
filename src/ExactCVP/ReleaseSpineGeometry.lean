import ExactCVP.ReleaseSpineProjection

/-!
# Geometry of every returned frame

The dimension threshold comes from `Next.eventually_next` once, before
quantification over lattices, arrays and positions. Both mass bounds use
the actual image at the cumulative cut. The successor is the variance
stored by the program, simultaneously for all allowed next depths.
-/

namespace CVPRelease.Spine

open CVP.FlagBasis CVP.Parameters CVP.RankGap Filter
open CVP.ParityMass.Discrete (rank)
open Pick ShortRank

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m n : ℕ} (L : AddSubgroup E)
    (B : (Fin m → ℝ) →ₗ[ℝ] E) (xs : Fin m → ℚ)

/-- All next depths, including zero and the maximum, at a fixed scale. -/
def LightAt (n : ℕ) (P : AddSubgroup E) (s : ℝ) : Prop :=
  ∀ J ≤ maxDepth n, 4 * 4 ^ J * mass (P : Set E) s ≤ (2 : ℝ) ^ padding n

/-- Guarantees for the one variance stored at a proper cut. The first
remaining column is indexed in the *current* basis. -/
structure Advance (n : ℕ) (f : Frame m) (ht : f.cut < f.cols) (v : ℚ) : Prop where
  returned : f.result.variance = some v
  successor : SuccessorSpec (f.data xs) (f.basis B) (Real.sqrt f.variance) n
    f.result.index ⟨f.cut, ht⟩ v
  scale : Next.ScaleSpec (f.source L B) (f.basis B) (Real.sqrt f.variance) n
    f.result.index ⟨f.cut, ht⟩ (Real.sqrt v)
  progress : f.cut < k (f.basis B)
    (r (Real.sqrt v) n (choose (suffixData (f.data xs) f.cut) v n))
  light : LightAt n (f.image L B) (Real.sqrt v)

/-- Geometric interpretation of one member of the returned list. The
suffix specifications include injectivity, the lattice identity, TwoHKZ
and exact rational GS squares, also when the projection is terminal. -/
structure FrameSpec (n : ℕ) (f : Frame m) : Prop where
  context : Context xs n f
  entry : Next.SuffixSpec L B xs f.start
  projection : Next.ProjectionSpec (f.source L B) (f.basis B) (Real.sqrt f.variance)
    n f.result.index f.cut
  localSuffix : Next.SuffixSpec (f.source L B) (f.basis B) (f.data xs) f.cut
  output : Next.SuffixSpec L B xs f.finish
  image_eq : projectedGroup (f.source L B) (flag (f.basis B) f.cut) = f.image L B
  source_rank : rank (f.source L B) = f.cols
  image_rank : rank (f.image L B) = f.remaining
  stop : f.result.variance = none ↔ f.cut = f.cols
  terminal : f.finish = m → f.image L B = ⊥ ∧
    ∀ s : ℝ, FiniteMass (f.image L B : Set E) s ∧ mass (f.image L B : Set E) s = 1
  light : LightAt n (f.image L B) (w (Real.sqrt f.variance) n f.result.index)
  advance : ∀ ht : f.cut < f.cols, ∃! v, Advance L B xs n f ht v

/-- Uniform even over frames of different input ranks. Membership of the
computed trace supplies the context, independently of the geometry. -/
theorem eventually_frame :
    ∀ᶠ n in atTop, ∀ {m : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (L : AddSubgroup E) (B : (Fin m → ℝ) →ₗ[ℝ] E)
      (xs : Fin m → ℚ) (f : Frame m),
      Function.Injective B → (L : Set E) = lattice B → TwoHKZ L B →
      (∀ j, (xs j : ℝ) = gsSquared B j) → Context xs n f → FrameSpec L B xs n f := by
  filter_upwards [Next.eventually_next.{u}] with n hnext
  intro m E _ _ _ L B xs f hB hL hHKZ hx hc
  obtain ⟨a, v, z⟩ := f
  have hz : z = Next.step (suffixData xs a) v n := hc.computed
  subst z
  let f := call xs a v n
  have hentry := Next.suffix_spec L B xs hB hL hHKZ hx f.start
  have hout := Next.suffix_spec L B xs hB hL hHKZ hx f.finish
  have him := f.image_eq L B hB hc.bounded
  obtain ⟨hin, hrank⟩ := f.ranks L B hB hL hc.bounded
  obtain ⟨hp, hsuf, hstop, hfull, hlight, hadv⟩ :=
    hnext (f.source L B) (f.basis B) (f.data xs) v hc.budget hentry.injective
      hentry.lattice_eq hentry.reduced hentry.exact_data hc.positive
  change FrameSpec L B xs n f
  refine ⟨hc, hentry, hp, hsuf, hout, him, hin, hrank, hstop, ?_, ?_, ?_⟩
  · intro h
    rw [← him]
    exact hfull (hstop.mp (hc.terminal.mpr h))
  · rw [← him]
    exact hlight
  · intro ht
    obtain ⟨u, hu, hsucc, hscale, hprog, hpay⟩ := hadv ht
    have he : f.result.variance = some u := hu
    refine ⟨u, ⟨he, hsucc, hscale, hprog, ?_⟩, fun y hy =>
      Option.some.inj (hy.returned.symm.trans he)⟩
    rw [← him]
    exact hpay

/-- A certified edge connects the recorded frames, including the
geometric progress inequality at the actual next minimizing index. -/
structure Link (n : ℕ) (f g : Frame m) : Prop where
  follows : Follows f g
  proper : f.cut < f.cols
  advance : Advance L B xs n f proper g.variance
  group_eq : g.source L B = f.image L B
  basis_eq : ∀ j : Fin g.cols, column (g.basis B) j =
    column (suffix (f.basis B) f.cut) (Fin.cast (follows.cols.trans f.remaining_eq) j)
  index_eq : g.result.index = choose (suffixData (f.data xs) f.cut) g.variance n
  progress : f.cut < k (f.basis B) (r (Real.sqrt g.variance) n g.result.index)
  rank_drop : rank (g.image L B) < rank (f.image L B)
  light : LightAt n (g.source L B) (Real.sqrt g.variance)

variable {L B xs} {f g : Frame m}

theorem FrameSpec.link (hf : FrameSpec L B xs n f) (hg : FrameSpec L B xs n g)
    (hB : Function.Injective B) (he : Follows f g) : Link L B xs n f g := by
  have ht : f.cut < f.cols := lt_of_le_of_ne f.cut_le (fun h => by
    have := hf.stop.mpr h
    rw [he.variance] at this
    contradiction)
  obtain ⟨v, hv, _⟩ := hf.advance ht
  have hvar : v = g.variance := Option.some.inj (hv.returned.symm.trans he.variance)
  subst v
  have hi : g.result.index = choose (suffixData (f.data xs) f.cut) g.variance n :=
    (he.step_eq hg.context).1
  refine ⟨he, ht, hv, he.source_eq L B, he.column_eq B hB hf.context.bounded, hi,
    ?_, ?_, ?_⟩
  · rw [hi]
    exact hv.progress
  · rw [hg.image_rank, hf.image_rank]
    exact he.rank_drop
  · rw [he.source_eq L B]
    exact hv.light

/-- The same conditions hold at equality of the two width candidates.
The projected mass then agrees with the one at the window width. -/
theorem Advance.at_window {ht : f.cut < f.cols} {v : ℚ}
    (h : Advance L B xs n f ht v)
    (hle : gsLength (f.basis B) ⟨f.cut, ht⟩ / (4 * (n : ℝ)) ≤
      w (Real.sqrt f.variance) n f.result.index) :
    Real.sqrt v = w (Real.sqrt f.variance) n f.result.index ∧
      mass (f.image L B : Set E) (Real.sqrt v) =
        mass (f.image L B : Set E) (w (Real.sqrt f.variance) n f.result.index) := by
  have he := h.successor.root.trans (max_eq_left hle)
  exact ⟨he, congrArg (mass (f.image L B : Set E)) he⟩

end CVPRelease.Spine
