import ExactCVP.ReleasePickChoice

/-!
# Successor variance and strict progress

At a proper cut we need only the first squared GS length in the suffix.
The successor variance is rational even when neither of its two candidate
square roots is rational. Every positive next index suffices for progress.
-/

namespace CVPRelease.Pick

open ShortRank CVP.FlagBasis InnerProductSpace

/-- Compute the next variance using only the current variance, the first
remaining squared length, the rank budget and the current index. -/
def nextVariance (sSq gSq : ℚ) (n i : ℕ) : ℚ :=
  max (wSq sSq n i) (rescale gSq 1 (16 * n * n))

/-- There is no successor variance when the suffix is empty. -/
def afterCut {m : ℕ} (xs : Fin m → ℚ) (sSq : ℚ) (n i t : ℕ) : Option ℚ :=
  if ht : t < m then some (nextVariance sSq (xs ⟨t, ht⟩) n i) else none

variable {m n i j : ℕ} {s g : ℝ} {sSq gSq : ℚ}

theorem afterCut_some (xs : Fin m → ℚ) (sSq : ℚ) (n i : ℕ) {t : ℕ} (ht : t < m) :
    afterCut xs sSq n i t = some (nextVariance sSq (xs ⟨t, ht⟩) n i) := by
  rw [afterCut, dite_eq_left ht]

theorem afterCut_none_iff (xs : Fin m → ℚ) (sSq : ℚ) (n i t : ℕ) :
    afterCut xs sSq n i t = none ↔ m ≤ t := by
  unfold afterCut
  split <;> simp_all

theorem nextVariance_eq (hn : 0 < n) (hg : 0 ≤ gSq) (sSq : ℚ) (i : ℕ) :
    nextVariance sSq gSq n i = max (wSq sSq n i) (gSq / (16 * (n : ℚ) ^ 2)) := by
  rw [nextVariance, rescale_eq hg _ _ (by positivity)]
  push_cast
  rw [mul_one, mul_assoc, sq]

theorem cast_nextVariance (hn : 0 < n) (hsq : (sSq : ℝ) = s ^ 2)
    (hgsq : (gSq : ℝ) = g ^ 2) (i : ℕ) :
    (nextVariance sSq gSq n i : ℝ) = max (w s n i ^ 2) (g ^ 2 / (16 * (n : ℝ) ^ 2)) := by
  have hg : 0 ≤ gSq := Rat.cast_nonneg (K := ℝ) |>.mp (hgsq.symm ▸ sq_nonneg g)
  rw [nextVariance_eq hn hg, Rat.cast_max, cast_wSq hsq]
  push_cast
  rw [hgsq]

/-- Real interpretation of the successor, used only in the proofs. -/
noncomputable def nextScale (s g : ℝ) (n i : ℕ) : ℝ :=
  max (w s n i) (g / (4 * (n : ℝ)))

theorem nextScale_pos (hs : 0 < s) (g : ℝ) (n i : ℕ) : 0 < nextScale s g n i :=
  (w_pos hs n i).trans_le (le_max_left ..)

theorem sqrt_nextVariance (hn : 0 < n) (hs : 0 < s) (hg : 0 ≤ g)
    (hsq : (sSq : ℝ) = s ^ 2) (hgsq : (gSq : ℝ) = g ^ 2) (i : ℕ) :
    Real.sqrt (nextVariance sSq gSq n i) = max (w s n i) (g / (4 * (n : ℝ))) := by
  rw [cast_nextVariance hn hsq hgsq, Real.sqrt_monotone.map_max,
    Real.sqrt_sq (w_pos hs n i).le, show 16 * (n : ℝ) ^ 2 = (4 * (n : ℝ)) ^ 2 by ring,
    ← div_pow, Real.sqrt_sq (by positivity)]

theorem nextVariance_sq (hn : 0 < n) (hs : 0 < s) (hg : 0 ≤ g)
    (hsq : (sSq : ℝ) = s ^ 2) (hgsq : (gSq : ℝ) = g ^ 2) (i : ℕ) :
    (nextVariance sSq gSq n i : ℝ) = nextScale s g n i ^ 2 := by
  have hp : (0 : ℝ) ≤ nextVariance sSq gSq n i := by
    rw [cast_nextVariance hn hsq hgsq]
    exact (sq_nonneg _).trans (le_max_left ..)
  rw [nextScale, ← sqrt_nextVariance hn hs hg hsq hgsq, Real.sq_sqrt hp]

theorem nextVariance_pos (hn : 0 < n) (hs : 0 < s) (hg : 0 ≤ g)
    (hsq : (sSq : ℝ) = s ^ 2) (hgsq : (gSq : ℝ) = g ^ 2) (i : ℕ) :
    0 < nextVariance sSq gSq n i := by
  rw [← Rat.cast_pos (K := ℝ), nextVariance_sq hn hs hg hsq hgsq]
  exact pow_pos (nextScale_pos hs g n i) _

/-- Even the next radius itself dominates g. The prefix scan allows 2r. -/
theorem first_le_next_r (hn : 0 < n) (hs : 0 < s) (g : ℝ) (i : ℕ) (hj : 1 ≤ j) :
    g ≤ r (nextScale s g n i) n j := by
  have h : g / (4 * (n : ℝ)) ≤ nextScale s g n i := le_max_right ..
  exact ((div_le_iff₀' (by positivity : 0 < 4 * (n : ℝ))).mp h).trans
    (four_mul_le_r hn (nextScale_pos hs g n i) hj)

section Suffix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : (Fin m → ℝ) →ₗ[ℝ] E)

/-- A first-column test alone proves that the prefix is nonempty. -/
theorem one_le_k (hm : 0 < m) {R : ℝ} (hR : 0 ≤ R)
    (hfirst : ‖gramSchmidt ℝ (column B) ⟨0, hm⟩‖ ≤ 2 * R) :
    1 ≤ k B R := by
  refine (le_gsPrefix_iff B hR).mpr ⟨hm, fun a ha => ?_⟩
  rw [show a = ⟨0, hm⟩ from Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha))]
  exact hfirst

/-- Apply to any nonempty successor basis. This uses its actual first
Gram–Schmidt length and makes no assumption about the remaining columns. -/
theorem next_prefix_pos (hm : 0 < m) (hn : 0 < n) (hs : 0 < s)
    (hg : ‖gramSchmidt ℝ (column B) ⟨0, hm⟩‖ = g) (i : ℕ) (hj : 1 ≤ j) :
    1 ≤ k B (r (nextScale s g n i) n j) := by
  have hr := (r_pos (nextScale_pos hs g n i) n j).le
  apply one_le_k B hm hr
  rw [hg]
  exact (first_le_next_r hn hs g i hj).trans (le_mul_of_one_le_left hr (by norm_num))

/-- Exact executable progress at the next minimizing index. The next call
keeps the original rank budget. -/
theorem next_lowerCut_pos (xs : Fin m → ℚ) (hm : 0 < m) (hn : 0 < n) (hs : 0 < s)
    (hx : ∀ a, (xs a : ℝ) = gsSquared B a) (hsq : (sSq : ℝ) = s ^ 2) (i : ℕ) :
    let v := nextVariance sSq (xs ⟨0, hm⟩) n i
    1 ≤ (lowerCut xs v n (choose xs v n)).val := by
  let g := ‖gramSchmidt ℝ (column B) ⟨0, hm⟩‖
  have he : (xs ⟨0, hm⟩ : ℝ) = g ^ 2 := by
    rw [hx, gsSquared, real_inner_self_eq_norm_sq]
  have hv := nextVariance_sq hn hs (norm_nonneg _) hsq he i
  dsimp only
  rw [lowerCut_eq xs _ B hx hv]
  exact next_prefix_pos B hm hn hs rfl i (choose_min xs _ hn).1

end Suffix

end CVPRelease.Pick
