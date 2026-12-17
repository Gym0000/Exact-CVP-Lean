import ExactCVP.ReleaseShortRank
import CVP.GaussianGrowth
import ExactCVP.ReleaseDepth

/-!
# Gaussian mass of a projection with few short directions

At a narrow width the zero vector alone accounts for more than half the
mass. At the requested width a low-dimensional slice does the same.
Growing only the slice between these two widths makes its rank the
exponent in the mass bound.

* `mass_le` applies to a discrete subgroup, and `projected_mass_le`
  also proves summability for the distinct image points of a projection.
* `mass_le_dyadic` and `eventually_mass_le_padding` give the explicit
  exponent and the dimension-only bound for the entire depth range.
* `mass_le_two_of_gap` uses only the lower bound on nonzero lengths
  at the successor width.
-/

namespace CVPRelease.Light

open CVP.RankGap CVP.GaussianMass
open CVP.ParityMass.Discrete (rank)
open CVP.Parameters Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : AddSubgroup E) {n g ℓ : ℕ} {s s' r w q : ℝ}

/-- The only term of the zero slice is the Gaussian weight at the origin. -/
theorem mass_slice_bot (s : ℝ) : mass (slice P ⊥ : Set E) s = 1 := by
  change (∑' x : slice P ⊥, weight s (x : E)) = 1
  rw [tsum_eq_single (0 : slice P ⊥)]
  · simp [weight]
  · intro x hx
    exact (hx (Subtype.ext ((Submodule.mem_bot ℝ).mp x.property.2))).elim

variable [FiniteDimensional ℝ E] [DiscreteTopology P]

/-- A closed ball containing only zero gives a strict mass bound. -/
theorem mass_lt_two (hrank : rank P ≤ n) (hn : 4 ≤ n) (hs : 0 < s)
    (hmin : ∀ x ∈ P, x ≠ 0 → (n : ℝ) * s < ‖x‖) :
    mass (P : Set E) s < 2 := by
  have hball : ∀ x ∈ P, ‖x‖ ≤ (n : ℝ) * s → x ∈ (⊥ : Submodule ℝ E) := by
    intro x hx hnorm
    exact (Submodule.mem_bot ℝ).mpr (by_contra fun h => (hmin x hx h).not_ge hnorm)
  have h := ShortRank.half_lt_slice_mass P ⊥ hrank hn hs hball
  rw [mass_slice_bot] at h
  linarith only [h]

/-- A gap at the successor width controls every positive width up to and
including that successor. The pointwise form also covers the zero group. -/
theorem mass_le_two_of_gap (hrank : rank P ≤ n) (hn : 4 ≤ n) (hw : 0 < w)
    (hws : w ≤ s') (hgap : ∀ x ∈ P, x ≠ 0 → 2 * (n : ℝ) * s' ≤ ‖x‖) :
    mass (P : Set E) w ≤ 2 := by
  have hs := hw.trans_le hws
  have hpos : 0 < (n : ℝ) * s' := mul_pos (by exact_mod_cast (show 0 < n by omega)) hs
  refine (mass_increases P hw hws).trans (mass_lt_two P hrank hn hs ?_).le
  intro x hx hne
  exact lt_of_lt_of_le (by linarith only [hpos]) (hgap x hx hne)

/-- The same gap test in terms of the infimum of nonzero lengths, with
the convention used by `ShortRank.suffixMinimum`. -/
theorem mass_le_two_of_minimum (hrank : rank P ≤ n) (hn : 4 ≤ n) (hw : 0 < w)
    (hws : w ≤ s') (hgap : 2 * (n : ℝ) * s' ≤ sInf (norm '' ((P : Set E) \ {0}))) :
    mass (P : Set E) w ≤ 2 := by
  apply mass_le_two_of_gap P hrank hn hw hws
  intro x hx hne
  exact hgap.trans (csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg y⟩
    ⟨x, ⟨hx, hne⟩, rfl⟩)

/-- With separation at least `r`, the ball of radius `n * (r / (2*n))`
has room to spare even when a shortest vector has length exactly `r`. -/
theorem mass_le_two_at_small_width (hrank : rank P ≤ n) (hn : 4 ≤ n) (hr : 0 < r)
    (hmin : ∀ x ∈ P, x ≠ 0 → r ≤ ‖x‖) :
    mass (P : Set E) (r / (2 * (n : ℝ))) ≤ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply mass_le_two_of_gap P hrank hn (by positivity) le_rfl
  rw [mul_div_cancel₀ _ (by positivity : 2 * (n : ℝ) ≠ 0)]
  exact hmin

variable (S : Submodule ℝ E)

/-- Only the slice grows from `t` to `w`. Its mass at `t` is bounded by
the mass of the whole group there, even if the slice spans less than `S`. -/
theorem mass_le_of_small_width {t : ℝ} (hrank : rank P ≤ n) (hn : 4 ≤ n)
    (ht : 0 < t) (htw : t ≤ w) (hsmall : mass (P : Set E) t ≤ 2)
    (hball : ∀ x ∈ P, ‖x‖ ≤ (n : ℝ) * w → x ∈ S) (hdim : Module.finrank ℝ S ≤ g) :
    mass (P : Set E) w ≤ 4 * (w / t) ^ g := by
  let _ := ShortRank.slice_discrete P S
  have hw := ht.trans_le htw
  have hsub : (slice P S : Set E) ⊆ (P : Set E) := fun _ hx => hx.1
  have hbase := (mass_mono (finite_mass P ht) hsub).trans hsmall
  have hpow := pow_le_pow_right₀ ((one_le_div ht).mpr htw)
    ((ShortRank.rank_slice_le P S).trans hdim)
  have h : mass (P : Set E) w / 2 ≤ (w / t) ^ g * 2 := calc
    _ ≤ mass (slice P S : Set E) w :=
      (ShortRank.half_lt_slice_mass P S hrank hn hw hball).le
    _ ≤ (w / t) ^ rank (slice P S) * mass (slice P S : Set E) t :=
      growth (slice P S) ht htw
    _ ≤ _ := mul_le_mul hpow hbase (mass_pos (finite_mass (slice P S) ht)).le (by positivity)
  linarith only [h]

/-- A separation radius and a dimension bound for the short directions
suffice for the mass estimate. Only the intrinsic rank has to be at most `n`. -/
theorem mass_le (hrank : rank P ≤ n) (hn : 4 ≤ n) (hr : 0 < r) (hrw : r ≤ w)
    (hmin : ∀ x ∈ P, x ≠ 0 → r < ‖x‖)
    (hball : ∀ x ∈ P, ‖x‖ ≤ (n : ℝ) * w → x ∈ S) (hdim : Module.finrank ℝ S ≤ g) :
    mass (P : Set E) w ≤ 4 * (2 * (n : ℝ) * w / r) ^ g := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < r / (2 * (n : ℝ)) := div_pos hr (by linarith only [hn'])
  have htw : r / (2 * (n : ℝ)) ≤ w :=
    (div_le_self hr.le (by linarith only [hn'])).trans hrw
  have hsmall := mass_le_two_at_small_width P hrank hn hr fun x hx hne => (hmin x hx hne).le
  have h := mass_le_of_small_width P S hrank hn ht htw hsmall hball hdim
  rwa [div_div_eq_mul_div, mul_comm w] at h

/-- For an orthogonal image of a discrete group the separation hypothesis
itself guarantees discreteness. Rank-nullity gives the rank bound, so the
only rank premise here concerns the source group. -/
theorem projected_mass_le (L : AddSubgroup E) [DiscreteTopology L] (U S : Submodule ℝ E)
    (hrank : rank L ≤ n) (hn : 4 ≤ n) (hr : 0 < r) (hrw : r ≤ w)
    (hmin : ∀ x ∈ projected L U, x ≠ 0 → r < ‖x‖)
    (hball : ∀ x ∈ projected L U, ‖x‖ ≤ (n : ℝ) * w → x ∈ S)
    (hdim : Module.finrank ℝ S ≤ g) :
    FiniteMass (projected L U) w ∧
      mass (projected L U) w ≤ 4 * (2 * (n : ℝ) * w / r) ^ g := by
  let G := ShortRank.projectedGroup L U
  have hG : rank G ≤ n := (Nat.le_add_right _ _).trans
    ((ShortRank.rank_projected_add_rank_slice L U).trans_le hrank)
  let _ : DiscreteTopology G := by
    rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_singleton_iff]
    refine ⟨r, hr, fun x hx => Subtype.ext ?_⟩
    rw [dist_zero_right] at hx
    exact by_contra fun h => (hmin x x.property h).not_ge hx.le
  exact ⟨finite_mass G (hr.trans_le hrw), mass_le G S hG hn hr hrw hmin hball hdim⟩

variable {N : ℝ}

/-- The width ratio contributes six powers of `N`, and `2*n` costs at most
one more. The initial scale `q` cancels. -/
theorem dyadic_scale_le (hN : N = 2 ^ ℓ) (hnN : 2 * (n : ℝ) ≤ N) (hq : 0 < q) :
    2 * (n : ℝ) * (N ^ 2 * q) / (q / N ^ 4) ≤ (2 : ℝ) ^ (7 * ℓ) := by
  have hpos : 0 < N := by rw [hN]; positivity
  calc
    _ ≤ N * (N ^ 2 * q) / (q / N ^ 4) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnN (by positivity)) (by positivity)
    _ = N ^ 7 := by field_simp
    _ = _ := by rw [hN, ← pow_mul, Nat.mul_comm ℓ]

/-- Exact integer exponent at the dyadic window. No loss from rounding
the cap on the dimension of the short directions is needed. -/
theorem mass_le_dyadic (hrank : rank P ≤ n) (hn : 4 ≤ n)
    (hN : N = 2 ^ ℓ) (hnN : 2 * (n : ℝ) ≤ N) (hq : 0 < q)
    (hmin : ∀ x ∈ P, x ≠ 0 → q / N ^ 4 < ‖x‖)
    (hball : ∀ x ∈ P, ‖x‖ ≤ (n : ℝ) * (N ^ 2 * q) → x ∈ S)
    (hdim : Module.finrank ℝ S ≤ g) (hg : g ≤ n / ℓ ^ 3) :
    mass (P : Set E) (N ^ 2 * q) ≤ (2 : ℝ) ^ (2 + 7 * ℓ * (n / ℓ ^ 3)) := by
  have h₁ : 1 ≤ N := by rw [hN]; exact one_le_pow₀ (by norm_num)
  have hpos := zero_lt_one.trans_le h₁
  have hrw : q / N ^ 4 ≤ N ^ 2 * q :=
    (div_le_self hq.le (one_le_pow₀ h₁)).trans (le_mul_of_one_le_left hq.le (one_le_pow₀ h₁))
  calc
    _ ≤ 4 * (2 * (n : ℝ) * (N ^ 2 * q) / (q / N ^ 4)) ^ (n / ℓ ^ 3) :=
      mass_le P S hrank hn (by positivity) hrw hmin hball (hdim.trans hg)
    _ ≤ 4 * ((2 : ℝ) ^ (7 * ℓ)) ^ (n / ℓ ^ 3) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (dyadic_scale_le hN hnN hq) _) (by norm_num)
    _ = _ := by rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]

/-- The scheduler's dyadic scale covers twice the original rank, including
the case where twice the rank is already a power of two. -/
theorem two_mul_le_pow_ell (n : ℕ) : 2 * (n : ℝ) ≤ (2 : ℝ) ^ ell n := by
  unfold ell
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (2 * n)

/-- With `ell n ≥ 28` the rank term costs at most a quarter of the
padding. Eight padding bits suffice to fit the two constant bits as well.
All divisions in this comparison are natural number divisions. -/
theorem exponent_le_half_padding (hℓ : 28 ≤ ell n) (hp : 8 ≤ padding n) :
    2 + 7 * ell n * (n / ell n ^ 3) ≤ padding n / 2 := by
  have h : 28 * (ell n * (n / ell n ^ 3)) ≤ padding n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < ell n by omega)
    calc
      _ ≤ ell n * (ell n * (n / ell n ^ 3)) * ell n := by gcongr
      _ = n / ell n ^ 3 * ell n ^ 3 := by ring
      _ ≤ n := Nat.div_mul_le_self _ _
      _ ≤ _ := Depth.rank_le_padding_mul_ell n
  rw [Nat.mul_assoc 7]
  omega

/-- A common dimension threshold for all depths and all real weights
bounded by the dyadic mass estimate. -/
theorem eventually_weight_le_padding :
    ∀ᶠ n in atTop, ∀ J ≤ maxDepth n, ∀ W : ℝ,
      W ≤ (2 : ℝ) ^ (2 + 7 * ell n * (n / ell n ^ 3)) →
        2 * 4 ^ J * W ≤ (2 : ℝ) ^ padding n := by
  filter_upwards [Depth.tendsto_ell.eventually (eventually_ge_atTop 28),
    Depth.tendsto_padding.eventually (eventually_ge_atTop 8), Depth.eventually_depth_bits]
    with n hℓ hp hdepth J hJ W hW
  have hhalf := hW.trans (pow_le_pow_right₀ (by norm_num) (exponent_le_half_padding hℓ hp))
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    Depth.weight_le_floor (M := 4 ^ J) rfl (hdepth J hJ) hhalf

universe u

/-- The dimension threshold precedes the depth, the ambient space, the
projected subgroup, the subspace of short directions and the scale. -/
theorem eventually_mass_le_padding :
    ∀ᶠ n in atTop, ∀ J ≤ maxDepth n,
      ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
        (P : AddSubgroup F) [DiscreteTopology P] (S : Submodule ℝ F) (q : ℝ),
        let N : ℝ := 2 ^ ell n
        rank P ≤ n → 0 < q →
        (∀ x ∈ P, x ≠ 0 → q / N ^ 4 < ‖x‖) →
        (∀ x ∈ P, ‖x‖ ≤ (n : ℝ) * (N ^ 2 * q) → x ∈ S) →
        Module.finrank ℝ S ≤ n / ell n ^ 3 →
          2 * 4 ^ J * mass (P : Set F) (N ^ 2 * q) ≤ (2 : ℝ) ^ padding n := by
  filter_upwards [eventually_ge_atTop 4, eventually_weight_le_padding] with n hn h J hJ
  intro F _ _ _ P _ S q N hrank hq hmin hball hdim
  exact h J hJ _ (mass_le_dyadic P S hrank hn rfl (two_mul_le_pow_ell n) hq
    hmin hball le_rfl hdim)

/-- The same padding pays for a large gap at any successor width. No
subspace or bound on its dimension is needed in this case. -/
theorem eventually_gap_le_padding :
    ∀ᶠ n in atTop, ∀ J ≤ maxDepth n,
      ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
        (P : AddSubgroup F) [DiscreteTopology P] (w s' : ℝ),
        rank P ≤ n → 0 < w → w ≤ s' →
        (∀ x ∈ P, x ≠ 0 → 2 * (n : ℝ) * s' ≤ ‖x‖) →
          2 * 4 ^ J * mass (P : Set F) w ≤ (2 : ℝ) ^ padding n := by
  filter_upwards [eventually_ge_atTop 4, eventually_weight_le_padding] with n hn h J hJ
  intro F _ _ _ P _ w s' hrank hw hws hgap
  apply h J hJ
  refine (mass_le_two_of_gap P hrank hn hw hws hgap).trans ?_
  exact le_self_pow₀ (by norm_num) (by omega)

end CVPRelease.Light
