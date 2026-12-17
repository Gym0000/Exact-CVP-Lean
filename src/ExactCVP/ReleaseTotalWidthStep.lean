import ExactCVP.ReleaseRecursiveWidth

/-!
# Cut progress and arithmetic budgets for an arbitrary ordered basis

The minimizing index is bounded by the search itself. At a proper cut the
next variance uses the first remaining squared length. The next scan on
the projected matrix reads exactly the suffix of the old squared lengths.
None of these facts needs a hypothesis about lattice reduction.
-/

namespace CVPRelease.TotalWidth

open RationalChart LevelBits
open RecursiveWidth (depth varianceAt varianceCap variance_succ)

variable {p m n W a : ℕ} {c : CVP.Parameters.Schedule}
    {A : Spec.Basis p m} {t : Fin p → ℚ} {v u : ℚ}

/-- Bounds on the actual search index, even for an empty matrix. -/
theorem index_bounds (A : Spec.Basis p m) (v : ℚ) (hn : 0 < n) :
    1 ≤ (Projector.step A v n).index ∧ (Projector.step A v n).index ≤ Pick.count n := by
  have h := Pick.choose_min (Projector.squares A) v hn
  exact ⟨h.1, h.2.1⟩

/-- Include the root digit when bounding the depth used by both readers. -/
theorem level_le (A : Spec.Basis p m) (v : ℚ) (hn : 0 < n) :
    depth n (Projector.step A v n).index + 1 ≤ CVP.Parameters.maxDepth n := by
  obtain ⟨lo, hi⟩ := index_bounds A v hn
  exact (RecPlan.order n hn lo).trans_le (Pick.depth_le_maxDepth hi)

/-- Recover the exact entry and variance used on a nonterminal branch. -/
theorem variance_eq (move : (Projector.step A v n).variance = some u) :
    let z := Projector.step A v n
    ∃ lt : z.cut.val < m,
      u = Pick.nextVariance v (Projector.squares A ⟨z.cut.val, lt⟩) n z.index := by
  intro z
  have lt : z.cut.val < m := lt_of_le_of_ne (Nat.le_of_lt_succ z.cut.isLt)
    (fun full => Option.some_ne_none u
      (move.symm.trans ((Projector.step_none_iff A v n).mpr full)))
  exact ⟨lt, Option.some.inj
    (move.symm.trans (Pick.afterCut_some (Projector.squares A) v n z.index lt))⟩

/-- The current cut may be zero. The *next* cut removes at least one
column from the image, so consecutive post-cut dimensions strictly drop.
This numerical statement holds even before invoking full column rank. -/
theorem progress (hm : m ≤ n) (hv : 0 < v)
    (move : (Projector.step A v n).variance = some u) :
    let k := (Projector.step A v n).cut.val
    let k' := (Projector.step (Projector.image A k) u n).cut.val
    k < m ∧ 0 < u ∧ 1 ≤ k' ∧ m-k-k' < m-k := by
  obtain ⟨lt, eq⟩ := variance_eq move
  have hp : (0 : ℝ) < v := Rat.cast_pos.mpr hv
  let z := Projector.step A v n
  have spec := (Pick.successor_spec (Projector.squares A) v (columnMap A) hm
    (Real.sqrt_pos.mpr hp) (Projector.cast_squares A) (Real.sq_sqrt hp.le).symm
    z.index ⟨z.cut.val, lt⟩).2
  dsimp only
  rw [Projector.step_image, eq]
  exact ⟨lt, spec.positive, spec.removes, spec.decreases⟩

/-- Projected lengths stay within the original determinant bound. Only
the single variance update is charged to the next depth. -/
theorem successor_fit (ok : Regime.Valid c n) (h : ChainInput n W A t)
    (fit : Spine.Fits (varianceAt p n W a) v)
    (move : (Projector.step A v n).variance = some u) :
    Spine.Fits (varianceAt p n W (a+1)) u := by
  obtain ⟨lt, eq⟩ := variance_eq move
  let j : Fin m := ⟨(Projector.step A v n).cut.val, lt⟩
  have hg : Spine.Fits (varianceAt p n W a) (Projector.squares A j) := by
    rw [Projector.squares_eq]
    exact (h.projections.lengthSq j).mono
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  rw [eq]
  have hn : 0 < n := (by decide : 0 < 4).trans_le ok.rank
  exact (fit.next hg (index_bounds A v hn).2).mono (variance_succ ok)

/-- The last scan is charged even when the next cut is full. -/
theorem window_fit (ok : Regime.Valid c n) (A : Spec.Basis p m)
    (fit : Spine.Fits (varianceAt p n W a) v) (ha : a ≤ n) :
    Spine.Fits (varianceCap p n W) (Pick.qSq v n (Projector.step A v n).index) := by
  have hn : 0 < n := (by decide : 0 < 4).trans_le ok.rank
  refine (fit.windows (index_bounds A v hn).2).1.mono ((variance_succ ok).trans ?_)
  unfold varianceCap varianceAt
  gcongr

end CVPRelease.TotalWidth
