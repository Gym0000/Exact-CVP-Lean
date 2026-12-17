import ExactCVP.ReleasePickWindows

/-!
# Choosing the projection window from squared lengths

Both rank calls for one candidate use the same ordered input. At the lower
endpoint the scan budget is one, since the radius is r itself. At the upper
endpoint the budget is the original rank n, even for a shorter suffix.
-/

namespace CVPRelease.Pick

open CVP.Parameters ShortRank

variable {m n i : ℕ} (xs : Fin m → ℚ) (sSq : ℚ)

/-- The first excluded column at radius r, or m if the scan is exhausted. -/
def lowerCut (n i : ℕ) : Fin (m + 1) := scan xs 1 (rSq sSq n i)

/-- The cut at radius n w. -/
def upperCut (n i : ℕ) : Fin (m + 1) := scan xs n (wSq sSq n i)

/-- Two exact squared comparisons per visited column at most, one per scan. -/
def gap (n i : ℕ) : ℕ := (upperCut xs sSq n i).val - (lowerCut xs sSq n i).val

/-- Positive indices are searched in order. No real number enters this function. -/
def choose (n : ℕ) : ℕ := search (gap xs sSq n) (count n)

theorem choose_min (hn : 0 < n) :
    let i := choose xs sSq n
    1 ≤ i ∧ i ≤ ell n ^ 3 ∧
      ∀ j, 1 ≤ j → j ≤ ell n ^ 3 → gap xs sSq n i ≤ gap xs sSq n j :=
  search_spec _ (count_pos hn)

/-- Exactly ℓ³ scores, with distinct indices. Each score uses two calls to
`shortPrefix`. Only the stored natural numbers are compared by the final fold. -/
theorem search_count (n : ℕ) :
    let table := scores (gap xs sSq n) (count n)
    table.length = ell n ^ 3 ∧ (table.map Prod.fst).Nodup ∧
      2 * table.length = 2 * ell n ^ 3 := by
  dsimp only
  rw [scores_length, scores_indices, count_eq]
  exact ⟨rfl, List.nodup_range', rfl⟩

/-- A scan visits all passing columns and, if present, the first failure. -/
def visits (cut : Fin (m + 1)) : ℕ := min m (cut.val + 1)

theorem visits_empty (test : Fin 0 → Bool) : visits (firstFailure test) = 0 := rfl

/-- The count follows the control flow of the scan. After one comparison,
only a passing test incurs the cost of scanning the tail. -/
theorem visits_step (test : Fin (m + 1) → Bool) :
    visits (firstFailure test) =
      1 + if test 0 then visits (firstFailure fun j : Fin m => test j.succ) else 0 := by
  rw [firstFailure, Fin.mk_zero]
  split <;> simp only [visits, Fin.val_succ] <;> omega

/-- Bound on squared-length tests in the search, including failed tests. -/
theorem search_tests_le (n : ℕ) :
    (∑ j ∈ Finset.range (count n),
      (visits (lowerCut xs sSq n (j + 1)) + visits (upperCut xs sSq n (j + 1)))) ≤
      2 * m * ell n ^ 3 := by
  calc
    _ ≤ ∑ _j ∈ Finset.range (count n), (m + m) :=
      Finset.sum_le_sum fun _ _ => Nat.add_le_add (min_le_left ..) (min_le_left ..)
    _ = _ := by simp [count_eq, two_mul, Nat.mul_comm]

section Rank

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : (Fin m → ℝ) →ₗ[ℝ] E) {s : ℝ}

/-- Natural-valued rank of the actual Gram–Schmidt cut. -/
noncomputable def k (x : ℝ) : ℕ := (gsPrefix B x).val

theorem k_le (x : ℝ) : k B x ≤ m := Nat.le_of_lt_succ (gsPrefix B x).isLt

/-- Monotonicity holds for nonnegative radii regardless of the order of
the individual lengths. -/
theorem k_mono : MonotoneOn (k B) (Set.Ici 0) := by
  intro x hx y hy hxy
  obtain ⟨hm, hp⟩ := (le_gsPrefix_iff B hx).mp le_rfl
  exact (le_gsPrefix_iff B hy).mpr ⟨hm, fun j hj =>
    (hp j hj).trans (mul_le_mul_of_nonneg_left hxy (by norm_num))⟩

/-- The gap used by the geometric projection argument. -/
noncomputable def rankGap (s : ℝ) (n i : ℕ) : ℕ :=
  k B (upper s n i) - k B (r s n i)

theorem lowerCut_eq (hx : ∀ j, (xs j : ℝ) = gsSquared B j) (hsq : (sSq : ℝ) = s ^ 2)
    (n i : ℕ) : lowerCut xs sSq n i = gsPrefix B (r s n i) := by
  rw [lowerCut, scan_eq_gsPrefix xs _ _ B hx (cast_rSq hsq n i), Nat.cast_one, one_mul]

theorem upperCut_eq (hx : ∀ j, (xs j : ℝ) = gsSquared B j) (hsq : (sSq : ℝ) = s ^ 2)
    (n i : ℕ) : upperCut xs sSq n i = gsPrefix B ((n : ℝ) * w s n i) :=
  scan_eq_gsPrefix xs n _ B hx (cast_wSq hsq n i)

theorem gap_eq_rankGap (hx : ∀ j, (xs j : ℝ) = gsSquared B j) (hsq : (sSq : ℝ) = s ^ 2)
    (n i : ℕ) : gap xs sSq n i = rankGap B s n i := by
  rw [gap, lowerCut_eq xs sSq B hx hsq, upperCut_eq xs sSq B hx hsq]
  rfl

theorem base_rank_le (hn : 0 < n) (hs : 0 < s) (hi : 1 ≤ i) :
    k B ((n : ℝ) * s) ≤ k B (r s n i) :=
  k_mono B (Set.mem_Ici.mpr (by positivity)) (r_pos hs n i).le (base_le_r hn hs hi)

/-- The averaged gap actually fits in the unused rank of the current basis. -/
theorem rankGap_le_remaining (hn : 0 < n) (hs : 0 < s)
    (hmin : ∀ j, 1 ≤ j → j ≤ count n → rankGap B s n i ≤ rankGap B s n j) :
    rankGap B s n i ≤ (m - k B (r s n 1)) / count n := by
  exact min_gap_le (lo := r s n) (hi := upper s n) (k_mono B) (fun x _ => k_le B x)
    (fun j _ => (r_pos hs n j).le)
    (fun j _ => (r_pos hs n j).le.trans (r_le_upper hn hs j))
    (fun j _ => r_le_upper hn hs j) (fun j _ => separated hs n j) (count_pos hn) hmin

/-- Geometric guarantees at a single index. No hypothesis on the
independence, reduction quality or lattice of B is required. -/
structure WindowSpec (s : ℝ) (n i : ℕ) : Prop where
  index_pos : 1 ≤ i
  index_le : i ≤ ell n ^ 3
  minimal : ∀ j, 1 ≤ j → j ≤ ell n ^ 3 → rankGap B s n i ≤ rankGap B s n j
  gap_le : k B ((n : ℝ) * w s n i) - k B (r s n i) ≤ n / ell n ^ 3
  base_le : k B ((n : ℝ) * s) ≤ k B (r s n i)
  tree_width : q s n i = Slack.r s (24 * ell n * i)
  depth_le : 24 * ell n * i ≤ maxDepth n

/-- Exact rational data select a minimizer for the real Gram–Schmidt ranks.
The bound on N is derived from the definition of ℓ. -/
theorem choose_spec (hm : m ≤ n) (hℓ : 1 ≤ ell n) (hs : 0 < s)
    (hx : ∀ j, (xs j : ℝ) = gsSquared B j) (hsq : (sSq : ℝ) = s ^ 2) :
    WindowSpec B s n (choose xs sSq n) := by
  have hn := (ell_pos_iff n).mp hℓ
  obtain ⟨hi, hi', hmin⟩ := choose_min xs sSq hn
  simp only [gap_eq_rankGap xs sSq B hx hsq] at hmin
  refine ⟨hi, hi', hmin, ?_, base_rank_le B hn hs hi, q_eq_slack .., depth_le_maxDepth hi'⟩
  exact (rankGap_le_remaining B hn hs hmin).trans
    (Nat.div_le_div_right ((Nat.sub_le _ _).trans hm))

/-- Input-only scale formulation. The positive real square root appears
solely in the specification. -/
theorem choose_spec_sqrt (hm : m ≤ n) (hn : 0 < n) (hs : 0 < sSq)
    (hx : ∀ j, (xs j : ℝ) = gsSquared B j) :
    WindowSpec B (Real.sqrt sSq) n (choose xs sSq n) := by
  have hp : (0 : ℝ) < sSq := by exact_mod_cast hs
  exact choose_spec xs sSq B hm (ell_pos hn) (Real.sqrt_pos.mpr hp) hx (Real.sq_sqrt hp.le).symm

end Rank

end CVPRelease.Pick
