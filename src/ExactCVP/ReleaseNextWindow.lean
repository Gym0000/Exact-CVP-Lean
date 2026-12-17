import ExactCVP.ReleasePick
import ExactCVP.ReleaseFlagWindow
import ExactCVP.ReleaseLight
import ExactCVP.ReleaseLeafWidth

/-!
# The selected flag and its Gaussian mass

The search uses the original dimension bound `n` even on a basis with only
`m` columns. The projected group is the image of the lattice under orthogonal
projection off the selected flag. Its rank is computed relative to `m`.
-/

namespace CVPRelease.Next

open CVP.FlagBasis CVP.GaussianMass CVP.Parameters CVP.RankGap
open CVP.ParityMass.Discrete (rank)
open Pick ShortRank

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m n i t d : ℕ} {s : ℝ}
    (L : AddSubgroup E) (B : (Fin m → ℝ) →ₗ[ℝ] E)

/-- Information at the lower cut, including the conditional saving for an
initial call. The mass estimate holds even without an initial reduction. -/
structure ProjectionSpec (s : ℝ) (n i t : ℕ) : Prop where
  positive : 0 < s
  window : WindowSpec B s n i
  cut_eq : t = k B (r s n i)
  le_cols : t ≤ m
  width : 2 * r s n i ≤ q s n i / (n : ℝ) ^ 2
  discrete : DiscreteTopology (projectedGroup L (flag B t))
  rank_eq : rank (projectedGroup L (flag B t)) = m - t
  finite : FiniteMass (projectedGroup L (flag B t) : Set E) (w s n i)
  mass_le : mass (projectedGroup L (flag B t) : Set E) (w s n i) ≤
    (2 : ℝ) ^ (2 + 7 * ell n * (n / ell n ^ 3))
  initial : ∀ d : ℕ, 16 * (d : ℝ) ≤ logRatio L s →
    16 * d ≤ k B ((n : ℝ) * s) ∧ 16 * d ≤ t ∧
      rank (projectedGroup L (flag B t)) + 16 * d ≤ m

/-- The saving holds at every positive index, with no lower bound on the
current rank. The first inequality also covers the fifteen doubled blocks. -/
theorem initial_rank_saving (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hm : m ≤ n) (hn : 0 < n) (hs : 0 < s) (hi : 1 ≤ i)
    (hd : 16 * (d : ℝ) ≤ logRatio L s) :
    let t := k B (r s n i)
    16 * d ≤ k B ((n : ℝ) * s) ∧ 16 * d ≤ t ∧
      rank (projectedGroup L (flag B t)) + 16 * d ≤ m := by
  have hbase := gsPrefix_rank_saving L B hB hL hHKZ hm hs hd
  have hcut := hbase.trans (base_rank_le B hn hs hi)
  let _ := discrete_of_basis L B hB hL
  have ht := k_le B (r s n i)
  refine ⟨hbase, hcut, ?_⟩
  rw [rank_projected_flag L B hB hL ht]
  omega

/-- The outer ball is in the perpendicular part of the larger flag.
Its dimension is exactly the gap minimized by the rational search. -/
theorem projection_spec (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hm : m ≤ n) (hn : 0 < n) (hs : 0 < s)
    (hw : WindowSpec B s n i) (ht : t = k B (r s n i)) :
    ProjectionSpec L B s n i t := by
  subst t
  have hN : (N n : ℝ) = 2 ^ ell n := by rw [N_eq, Nat.cast_pow, Nat.cast_ofNat]
  have hnN := (Light.two_mul_le_pow_ell n).trans_eq hN.symm
  have hwide : 2 * r s n i ≤ q s n i / (n : ℝ) ^ 2 := by
    rw [r, q, hN]
    exact (LeafWidth.scale_bounds hn (ell_pos hn) (Light.two_mul_le_pow_ell n)
      hw.index_pos hs).2.2
  obtain ⟨_, _, hrank, hdisc, hsep, hball, hdim⟩ :=
    FlagWindow.gsPrefix_window L B hB hL hHKZ (r_pos hs n i) (r_le_upper hn hs i)
  let S := flag B (k B (r s n i))
  let U := flag B (k B (upper s n i))
  let P := projectedGroup L S
  let _ : DiscreteTopology P := hdisc
  have hr : rank P ≤ n := hrank.trans_le ((Nat.sub_le _ _).trans hm)
  refine ⟨hs, hw, rfl, k_le B _, hwide, hdisc, hrank, finite_mass P (w_pos hs n i), ?_,
    fun _ hd => initial_rank_saving L B hB hL hHKZ hm hn hs hw.index_pos hd⟩
  by_cases hfour : 4 ≤ n
  · exact Light.mass_le_dyadic P (U ⊓ Sᗮ) hr hfour hN hnN (q_pos hs n i)
      hsep hball hdim.le hw.gap_le
  -- The direct flag estimate also works below the tail lemma's rank threshold.
  let C := max 1 (2 * (n : ℝ) * w s n i / r s n i)
  have hC : C ≤ (2 : ℝ) ^ (7 * ell n) :=
    max_le (one_le_pow₀ (by norm_num)) (Light.dyadic_scale_le hN hnN (q_pos hs n i))
  calc
    _ ≤ 2 * C ^ rankGap B s n i :=
      (FlagWindow.gsPrefix_light L B hB hL hHKZ (r_pos hs n i) (r_le_upper hn hs i)
        ((Nat.sub_le _ _).trans hm) (w_pos hs n i) le_rfl).2
    _ ≤ 4 * ((2 : ℝ) ^ (7 * ell n)) ^ (n / ell n ^ 3) := by
      have h₁ : 1 ≤ C := le_max_left ..
      have hg : rankGap B s n i ≤ n / ell n ^ 3 := hw.gap_le
      have h₀ := zero_le_one.trans h₁
      exact mul_le_mul (by norm_num) ((pow_le_pow_right₀ h₁ hg).trans
        (pow_le_pow_left₀ h₀ hC _)) (pow_nonneg h₀ _) (by norm_num)
    _ = _ := by rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]

variable {L B}

/-- A width certified at the largest scheduled reduction works
simultaneously for the two smaller reductions as well. -/
theorem ProjectionSpec.scheduled (H : ProjectionSpec L B s n i t) (c : Schedule)
    (hwidth : 16 * (hot c n : ℝ) ≤ logRatio L s)
    (hd : d = hot c n ∨ d = labels c n ∨ d = cold c n) :
    15 * d ≤ k B ((n : ℝ) * s) ∧ 16 * d ≤ t ∧
      rank (projectedGroup L (flag B t)) + 16 * d ≤ m := by
  have hle : d ≤ hot c n := by
    have h₁ : cold c n ≤ labels c n := Nat.div_le_self _ _
    have h₂ : labels c n ≤ hot c n := Nat.div_le_self _ _
    rcases hd with rfl | rfl | rfl
    · exact le_rfl
    · exact h₂
    · exact h₁.trans h₂
  obtain ⟨hbase, hcut, hsave⟩ := H.initial d
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (by norm_num : (0 : ℝ) ≤ 16)).trans hwidth)
  exact ⟨by omega, hcut, hsave⟩

end CVPRelease.Next
