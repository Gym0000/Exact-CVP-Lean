import ExactCVP.ReleaseSpinePlan

/-!
# Strict progress on rational inputs

The first remaining entry passes the new lower test. This argument only
requires nonnegative entries, even if no lattice realizing them is supplied.
-/

namespace CVPRelease.Spine

open Pick ShortRank

variable {m n a : ℕ} {xs : Fin m → ℚ} {v u : ℚ} {f g : Frame m}

/-- A frame is the actual result on the indicated suffix with the original budget. -/
structure Context (xs : Fin m → ℚ) (n : ℕ) (f : Frame m) : Prop where
  bounded : f.start ≤ m
  budget : f.cols ≤ n
  positive : 0 < f.variance
  computed : f.result = Next.step (f.data xs) f.variance n

theorem Context.eq_call (h : Context xs n f) :
    f = call xs f.start f.variance n := by
  cases f
  exact congrArg (Frame.mk _ _) h.computed

theorem Context.terminal (h : Context xs n f) :
    f.result.variance = none ↔ f.finish = m := by
  rw [Frame.none_iff xs f h.computed]
  have := h.bounded
  unfold Frame.finish Frame.cols
  omega

theorem Context.variance_eq (h : Context xs n f) (ht : f.finish < m) :
    f.result.variance =
      some (nextVariance f.variance (xs ⟨f.finish, ht⟩) n f.result.index) := by
  have hp : f.cut < f.cols := by
    unfold Frame.finish at ht
    unfold Frame.cols
    omega
  have he : f.result.variance =
      afterCut (f.data xs) f.variance n f.result.index f.cut := by
    unfold Frame.cut
    rw [h.computed]
    rfl
  rw [he, afterCut_some _ _ _ _ hp]
  rfl

/-- The next minimizing cut is positive for any preceding index, even when the
original cut removed nothing. The comparison accepts equality. -/
theorem next_call_pos (hn : 0 < n) (hx : ∀ j, 0 ≤ xs j) (hv : 0 < v)
    (ha : a < m) (i : ℕ) :
    let u := nextVariance v (xs ⟨a, ha⟩) n i
    0 < u ∧ 0 < (call xs a u n).cut := by
  intro u
  let s := Real.sqrt v
  let g := Real.sqrt (xs ⟨a, ha⟩)
  let ys := suffixData xs a
  let j := choose ys u n
  have hs : 0 < s := Real.sqrt_pos.mpr (Rat.cast_pos.mpr hv)
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  have hsq : (v : ℝ) = s ^ 2 := (Real.sq_sqrt (Rat.cast_nonneg.mpr hv.le)).symm
  have hgq : (xs ⟨a, ha⟩ : ℝ) = g ^ 2 :=
    (Real.sq_sqrt (Rat.cast_nonneg.mpr (hx _))).symm
  have hu : (u : ℝ) = nextScale s g n i ^ 2 := nextVariance_sq hn hs hg hsq hgq i
  have hr := cast_rSq hu n j
  have hr' : 0 ≤ rSq u n j :=
    (Rat.cast_nonneg (K := ℝ)).mp (hr.symm ▸ sq_nonneg _)
  refine ⟨nextVariance_pos hn hs hg hsq hgq i, ?_⟩
  change 1 ≤ (scan ys 1 (rSq u n j)).val
  rw [scan_eq_shortPrefix ys 1 _ (fun b => hx (offset a b)) hr', shortPrefix,
    le_squaredPrefix_iff]
  refine ⟨Nat.sub_pos_of_lt ha, fun b hb => ?_⟩
  have he : offset a b = (⟨a, ha⟩ : Fin m) := Fin.ext (by
    change a + b.val = a
    omega)
  have hle := first_le_next_r hn hs g i (choose_min ys u hn).1
  have hrr := (r_pos (nextScale_pos hs g n i) n j).le
  change xs (offset a b) ≤ _
  rw [he, ← Rat.cast_le (K := ℝ)]
  push_cast
  rw [hgq, hr, ← mul_pow]
  exact sq_le_sq₀ hg (by positivity) |>.mpr
    (hle.trans (le_mul_of_one_le_left hrr (by norm_num)))

/-- The two frames use the very same successor variance. Strict progress
is required of the second frame, with no condition on the first cut. -/
structure Follows (f g : Frame m) : Prop where
  start : g.start = f.finish
  variance : f.result.variance = some g.variance
  removes : 0 < g.cut

namespace Follows

theorem cols (h : Follows f g) : g.cols = f.remaining :=
  congrArg (m - ·) h.start

theorem rank_drop (h : Follows f g) : g.remaining < f.remaining := by
  rw [g.remaining_eq, ← h.cols]
  exact Nat.sub_lt (h.removes.trans_le g.cut_le) h.removes

theorem finish_lt (h : Follows f g) : f.finish < g.finish := by
  change f.finish < g.start + g.cut
  rw [h.start]
  exact Nat.lt_add_of_pos_right h.removes

/-- The slice addressed by the new cumulative offset is precisely the
rational tail of the preceding call, entry by entry. -/
theorem data_eq (h : Follows f g) (xs : Fin m → ℚ) (j : Fin g.cols) :
    g.data xs j = suffixData (f.data xs) f.cut
      (Fin.cast (h.cols.trans f.remaining_eq) j) := by
  apply congrArg xs
  apply Fin.ext
  change g.start + j.val = f.start + (f.cut + j.val)
  rw [h.start, Frame.finish, Nat.add_assoc]

end Follows

theorem Context.next (h : Context xs n f) (hx : ∀ j, 0 ≤ xs j)
    (hu : f.result.variance = some u) :
    0 < u ∧ Follows f (call xs f.finish u n) := by
  have ht := lt_of_le_of_ne (f.finish_le h.bounded) (fun he => by
    rw [h.terminal.mpr he] at hu
    contradiction)
  have hn : 0 < n := by
    have := h.budget
    unfold Frame.cols at this
    unfold Frame.finish at ht
    omega
  rw [h.variance_eq ht, Option.some.injEq] at hu
  subst u
  obtain ⟨hp, hcut⟩ := next_call_pos hn hx h.positive ht f.result.index
  exact ⟨hp, rfl, h.variance_eq ht, hcut⟩

end CVPRelease.Spine
