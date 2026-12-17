import ExactCVP.ReleaseShortRank
import CVP.RankGap
import CVP.TreeInventory
import ExactCVP.ReleasePickSuffix

/-!
# Exact finite choice of a projection window

`choose xs sSq n` minimizes the increase of the longest short GS prefix from
r to n w. The input consists of the squared lengths in column order, the
positive rational variance and the original rank budget. See `choose_spec`
and `choose_spec_sqrt` for the geometric guarantees, and `search_count` and
`search_tests_le` for the finite search bounds.

`afterCut` handles any supplied cut. At a proper cut, `successor_spec` proves
the variance formula, identifies the next window on the actual projected
suffix, and proves that the next lower cut is nonempty. `choose_step` combines
the results for the selected lower cut, including termination and strict
progress measured in the original column order.
-/

namespace CVPRelease.Pick

open CVP.Parameters CVP.FlagBasis ShortRank InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n i j : ℕ} {s g : ℝ}

/-- Every positive next index reaches at least the previous upper endpoint. -/
theorem upper_le_next_r (hn : 0 < n) (hs : 0 < s) (g : ℝ) (i : ℕ) (hj : 1 ≤ j) :
    upper s n i ≤ r (nextScale s g n i) n j := by
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg n)).trans
    (base_le_r hn (nextScale_pos hs g n i) hj)

variable (xs : Fin m → ℚ) (sSq : ℚ) (B : (Fin m → ℝ) →ₗ[ℝ] E)

/-- Length of the first GS vector left by cutting just before a. -/
noncomputable def gsLength (a : Fin m) : ℝ := ‖gramSchmidt ℝ (column B) a‖

variable [FiniteDimensional ℝ E]

/-- Guarantees for the returned variance at a proper cut. The data for
the next search are the unmodified tail beginning at a. -/
structure SuccessorSpec (s : ℝ) (n i : ℕ) (a : Fin m) (v : ℚ) : Prop where
  positive : 0 < v
  variance : (v : ℝ) = max (w s n i ^ 2) (gsLength B a ^ 2 / (16 * (n : ℝ) ^ 2))
  root : Real.sqrt v = max (w s n i) (gsLength B a / (4 * (n : ℝ)))
  next_window : WindowSpec (suffix B a.val) (Real.sqrt v) n (choose (suffixData xs a.val) v n)
  first_le : gsLength B a ≤ r (Real.sqrt v) n (choose (suffixData xs a.val) v n)
  cut_eq : let ys := suffixData xs a.val
           let j := choose ys v n
           (lowerCut ys v n j).val = k (suffix B a.val) (r (Real.sqrt v) n j)
  removes : let ys := suffixData xs a.val
            1 ≤ (lowerCut ys v n (choose ys v n)).val
  decreases : let ys := suffixData xs a.val
              m - a.val - (lowerCut ys v n (choose ys v n)).val < m - a.val

/-- A single squared entry suffices to update the variance. The next call
uses all remaining columns in order and the same n. -/
theorem successor_spec (hm : m ≤ n) (hs : 0 < s)
    (hx : ∀ a, (xs a : ℝ) = gsSquared B a) (hsq : (sSq : ℝ) = s ^ 2)
    (i : ℕ) (a : Fin m) :
    let v := nextVariance sSq (xs a) n i
    afterCut xs sSq n i a.val = some v ∧ SuccessorSpec xs B s n i a v := by
  have hp := Nat.sub_pos_of_lt a.isLt
  have hn : 0 < n := (Nat.zero_le a.val).trans_lt (a.isLt.trans_le hm)
  let v := nextVariance sSq (xs a) n i
  let ys := suffixData xs a.val
  let j := choose ys v n
  have hg : 0 ≤ gsLength B a := norm_nonneg _
  have hgsq : (xs a : ℝ) = gsLength B a ^ 2 := by
    rw [hx, gsSquared, real_inner_self_eq_norm_sq, gsLength]
  have hv : 0 < v := nextVariance_pos hn hs hg hsq hgsq i
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hroot : Real.sqrt v = nextScale s (gsLength B a) n i :=
    sqrt_nextVariance hn hs hg hsq hgsq i
  have hy := suffixData_exact B xs hx a.val
  have hw := choose_spec_sqrt ys v (suffix B a.val) ((Nat.sub_le _ _).trans hm) hn hv hy
  have hcut : (lowerCut ys v n j).val = k (suffix B a.val) (r (Real.sqrt v) n j) := by
    rw [lowerCut_eq ys v _ hy (Real.sq_sqrt hv'.le).symm]
    rfl
  have hpos : 1 ≤ (lowerCut ys v n j).val :=
    next_lowerCut_pos (suffix B a.val) ys hp hn hs hy hsq i
  refine ⟨afterCut_some xs sSq n i a.isLt, hv, cast_nextVariance hn hsq hgsq i, hroot,
    hw, ?_, hcut, hpos, Nat.sub_lt hp hpos⟩
  change gsLength B a ≤ r (Real.sqrt v) n j
  rw [hroot]
  exact first_le_next_r hn hs _ _ hw.index_pos

/-- If the current cut is anywhere up to the upper rank, the next lower
cut strictly increases the cumulative number of removed columns. -/
theorem SuccessorSpec.cumulative {a : Fin m} {v : ℚ}
    (H : SuccessorSpec xs B s n i a v) (hn : 0 < n) (hs : 0 < s)
    (ha : a.val ≤ k B (upper s n i)) :
    let ys := suffixData xs a.val
    let j := choose ys v n
    k B (r (Real.sqrt v) n j) = a.val + (lowerCut ys v n j).val ∧
      a.val < k B (r (Real.sqrt v) n j) := by
  let j := choose (suffixData xs a.val) v n
  have hR : upper s n i ≤ r (Real.sqrt v) n j := by
    rw [H.root]
    exact upper_le_next_r hn hs _ _ H.next_window.index_pos
  have hu : 0 ≤ upper s n i := (r_pos hs n i).le.trans (r_le_upper hn hs i)
  have he := k_eq_add_suffix B (hu.trans hR) (ha.trans (k_mono B hu (hu.trans hR) hR))
  dsimp only
  rw [he, ← H.cut_eq]
  exact ⟨rfl, Nat.lt_add_of_pos_right H.removes⟩

/-- End-to-end statement with the positive rational variance as the sole
scale input. A full cut stops. Otherwise the next minimizing lower cut
removes at least one further column of the actual projected suffix. -/
theorem choose_step (hm : m ≤ n) (hn : 0 < n) (hs : 0 < sSq)
    (hx : ∀ a, (xs a : ℝ) = gsSquared B a) :
    let s := Real.sqrt sSq
    let i := choose xs sSq n
    let t := (lowerCut xs sSq n i).val
    WindowSpec B s n i ∧ t = k B (r s n i) ∧
      (afterCut xs sSq n i t = none ↔ t = m) ∧
      ∀ ht : t < m, ∃ v, afterCut xs sSq n i t = some v ∧
        SuccessorSpec xs B s n i ⟨t, ht⟩ v ∧
        t < k B (r (Real.sqrt v) n (choose (suffixData xs t) v n)) := by
  let s := Real.sqrt sSq
  let i := choose xs sSq n
  let t := (lowerCut xs sSq n i).val
  have hp : (0 : ℝ) < sSq := by exact_mod_cast hs
  have hpos : 0 < s := Real.sqrt_pos.mpr hp
  have hsq : (sSq : ℝ) = s ^ 2 := (Real.sq_sqrt hp.le).symm
  have he : t = k B (r s n i) := congrArg Fin.val (lowerCut_eq xs sSq B hx hsq n i)
  have ht : t ≤ m := Nat.le_of_lt_succ (lowerCut xs sSq n i).isLt
  refine ⟨choose_spec_sqrt xs sSq B hm hn hs hx, he, ?_, fun h => ?_⟩
  · rw [afterCut_none_iff]
    exact ⟨fun h => le_antisymm ht h, fun h => h.ge⟩
  · obtain ⟨hv, H⟩ := successor_spec xs sSq B hm hpos hx hsq i ⟨t, h⟩
    have hr := (r_pos hpos n i).le
    have hu := r_le_upper hn hpos i
    have ha := he.trans_le (k_mono B hr (hr.trans hu) hu)
    exact ⟨_, hv, H, (H.cumulative xs B hn hpos ha).2⟩

end CVPRelease.Pick
