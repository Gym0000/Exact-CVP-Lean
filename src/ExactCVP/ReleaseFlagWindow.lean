import ExactCVP.ReleaseShortRank

/-!
# Geometry between two Gram–Schmidt cuts

The image after the first cut is a discrete group in the ambient space.
Projecting it again at the second cut forgets the choice of lift. This lets
us locate its entire closed ball using only the norm of each image point.

`gsPrefix_window` gives the geometry. `gsPrefix_window_coordinates` supplies
integral lifts supported between the cuts. The last section derives the
Gaussian mass estimates `gsPrefix_light` and `gsPrefix_light_next`.
-/

noncomputable section
namespace CVPRelease.FlagWindow

open CVP.FlagBasis CVP.RankGap InnerProductSpace
open CVP.ParityMass.Discrete (rank)
open scoped InnerProductSpace
open ShortRank

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m k j : ℕ} (L : AddSubgroup E) (B : (Fin m → ℝ) →ₗ[ℝ] E) {r R : ℝ}

/-- Increasing a nonnegative radius preserves every successful test before the cut. -/
theorem gsPrefix_mono (hr : 0 ≤ r) (hrR : r ≤ R) :
    (gsPrefix B r).val ≤ (gsPrefix B R).val := by
  obtain ⟨hk, hpass⟩ := (le_gsPrefix_iff B hr).mp le_rfl
  exact (le_gsPrefix_iff B (hr.trans hrR)).mpr
    ⟨hk, fun i hi => (hpass i hi).trans (mul_le_mul_of_nonneg_left hrR zero_le_two)⟩

variable [FiniteDimensional ℝ E]

/-- The part of the larger flag perpendicular to the smaller one has exactly
the dimension difference, even when the basis does not span the ambient space. -/
theorem finrank_flag_window (hB : Function.Injective B) (hkj : k ≤ j) (hjm : j ≤ m) :
    Module.finrank ℝ ↥(flag B j ⊓ (flag B k)ᗮ) = j - k := by
  rw [inf_comm]
  apply Submodule.finrank_add_inf_finrank_orthogonal' (flag_mono B hkj)
  rw [finrank_flag B hB (hkj.trans hjm), finrank_flag B hB hjm, Nat.add_sub_of_le hkj]

/-- Projecting off a nested pair of subspaces is the same as projecting
off the larger one directly. There is no restriction on the lift `x`. -/
theorem project_nested {S U : Submodule ℝ E} (hSU : S ≤ U) (x : E) :
    Uᗮ.starProjection (Sᗮ.starProjection x) = Uᗮ.starProjection x :=
  DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le
    (Submodule.orthogonal_le hSU)) x

/-- The second projection of an image point lies in the actual image of
the original lattice, even when the point has no short lift. -/
theorem project_mem_projectedGroup {S U : Submodule ℝ E} (hSU : S ≤ U)
    {y : E} (hy : y ∈ projectedGroup L S) :
    Uᗮ.starProjection y ∈ projectedGroup L U := by
  change y ∈ projected L S at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, hx, (project_nested hSU x).symm⟩

/-- The two-step projection has exactly the same image as the outer cut. -/
theorem projectedGroup_nested {S U : Submodule ℝ E} (hSU : S ≤ U) :
    projectedGroup (projectedGroup L S) U = projectedGroup L U := by
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact project_mem_projectedGroup L hSU hy
  · intro z hz
    change z ∈ projected L U at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨Sᗮ.starProjection x, ⟨x, hx, rfl⟩, project_nested hSU x⟩

/-- The lattice points in the window have rank equal to its real dimension.
They form the kernel of the second projection on the first image. -/
theorem rank_slice_window (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hkj : k ≤ j) (hjm : j ≤ m) :
    let S := flag B k
    let U := flag B j
    rank (slice (projectedGroup L S) (U ⊓ Sᗮ)) = j - k := by
  let S := flag B k
  let U := flag B j
  let P := projectedGroup L S
  have he : slice P (U ⊓ Sᗮ) = slice P U := by
    ext y
    change y ∈ P ∧ y ∈ U ∧ y ∈ Sᗮ ↔ y ∈ P ∧ y ∈ U
    refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
    obtain ⟨x, _, rfl⟩ := (show y ∈ projected L S from h.1)
    exact Sᗮ.starProjection_apply_mem x
  let _ := discrete_of_basis L B hB hL
  let _ : DiscreteTopology P := projected_flag_discrete L B hB hL k
  have hr := rank_projected_add_rank_slice P U
  change rank (slice P (U ⊓ Sᗮ)) = j - k
  rw [he]
  unfold P S U at hr
  rw [projectedGroup_nested L (flag_mono B hkj), rank_projected_flag L B hB hL hjm,
    rank_projected_flag L B hB hL (hkj.trans hjm)] at hr
  change m - j + rank (slice P U) = m - k at hr
  omega

/-- Exhausting the basis kills the entire image, also for an empty basis. -/
theorem projectedGroup_full (hB : Function.Injective B) (hL : (L : Set E) = lattice B) :
    projectedGroup L (flag B m) = ⊥ := by
  apply eq_bot_iff.mpr
  intro y hy
  change y ∈ projected L (flag B m) at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact (projection_eq_zero_iff _ _).mpr (lattice_subset_flag B hB (hL ▸ hx))

/-- Once the first scan exhausts the basis, the window is zero and the
projected sum has just its origin term. No next column or positive rank
budget is needed. -/
theorem gsPrefix_full (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hr : 0 ≤ r) (hrR : r ≤ R) (hk : (gsPrefix B r).val = m) (w : ℝ) :
    let k := (gsPrefix B r).val
    let j := (gsPrefix B R).val
    let P := projectedGroup L (flag B k)
    j = m ∧ P = ⊥ ∧ flag B j ⊓ (flag B k)ᗮ = ⊥ ∧
      FiniteMass (P : Set E) w ∧ mass (P : Set E) w = 1 := by
  have hj := le_antisymm (Nat.le_of_lt_succ (gsPrefix B R).isLt)
    (hk.symm.trans_le (gsPrefix_mono B hr hrR))
  dsimp only
  rw [hk, hj, projectedGroup_full L B hB hL, Submodule.inf_orthogonal_eq_bot]
  refine ⟨rfl, rfl, rfl, ?_⟩
  change FiniteMass ({0} : Set E) w ∧ mass ({0} : Set E) w = 1
  refine ⟨(hasSum_fintype _).summable, ?_⟩
  rw [mass, tsum_singleton]
  simp [weight]

/-- At a proper cut the first excluded Gram–Schmidt vector is itself a
nonzero image point. Its half-length bounds every nonzero image point
from below, and strictly exceeds the radius used by the scan. -/
theorem gsPrefix_next (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hr : 0 ≤ r) (hk : (gsPrefix B r).val < m) :
    let i : Fin m := ⟨(gsPrefix B r).val, hk⟩
    let v := gramSchmidt ℝ (column B) i
    let P := projectedGroup L (flag B i.val)
    2 * r < ‖v‖ ∧ v ∈ P ∧ v ≠ 0 ∧
      ∀ y ∈ P, y ≠ 0 → ‖v‖ / 2 ≤ ‖y‖ := by
  let i : Fin m := ⟨(gsPrefix B r).val, hk⟩
  exact ⟨((gsPrefix_eq_iff B hr).mp rfl).2.2 hk,
    ⟨column B i, hL.symm ▸ column_mem_lattice B i, project_column_eq_gs B i⟩,
    gramSchmidt_ne_zero i (columns_independent B hB), (twoHKZ_iff L B hB hL).mp hHKZ i⟩

/-- The first excluded length gives a strictly larger width than `r / (2n)`.
The closed ball of radius `n * a` is trivial. At twice that radius the
HKZ inequality permits equality. -/
theorem gsPrefix_next_width (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hr : 0 < r) (hk : (gsPrefix B r).val < m) {n : ℕ} (hn : 0 < n) :
    let k := (gsPrefix B r).val
    let g := ‖gramSchmidt ℝ (column B) ⟨k, hk⟩‖
    let a := g / (4 * (n : ℝ))
    let P := projectedGroup L (flag B k)
    r / (2 * (n : ℝ)) < a ∧ 0 < a ∧ 2 * (n : ℝ) * a = g / 2 ∧
      (∀ y ∈ P, y ≠ 0 → 2 * (n : ℝ) * a ≤ ‖y‖) ∧
      (∀ y ∈ P, ‖y‖ ≤ (n : ℝ) * a → y = 0) := by
  let g := ‖gramSchmidt ℝ (column B) ⟨(gsPrefix B r).val, hk⟩‖
  let a := g / (4 * (n : ℝ))
  obtain ⟨hg, _, _, hmin⟩ := gsPrefix_next L B hB hL hHKZ hr.le hk
  have hwide : r / (2 * (n : ℝ)) < a := by
    calc
      _ = 2 * r / (4 * (n : ℝ)) := by ring
      _ < _ := div_lt_div_of_pos_right hg (by positivity)
  have ha : 0 < a := lt_trans (by positivity) hwide
  have he : 2 * (n : ℝ) * a = g / 2 := by unfold a; field_simp; ring
  have hsep : ∀ y ∈ projectedGroup L (flag B (gsPrefix B r).val), y ≠ 0 →
      2 * (n : ℝ) * a ≤ ‖y‖ := by
    rw [he]
    exact hmin
  refine ⟨hwide, ha, he, hsep, ?_⟩
  intro y hy hnorm
  by_contra hne
  linarith only [hsep y hy hne, hnorm, show 0 < (n : ℝ) * a by positivity]

/-- The closed ball at the cutting radius contains only the origin in
the projected group. At the full cut there is no next vector to test. -/
theorem gsPrefix_separation (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hr : 0 ≤ r) :
    ∀ y ∈ projectedGroup L (flag B (gsPrefix B r).val), y ≠ 0 → r < ‖y‖ := by
  intro y hy hne
  rcases (Nat.le_of_lt_succ (gsPrefix B r).isLt).eq_or_lt with h | h
  · rw [h, projectedGroup_full L B hB hL] at hy
    exact (hne (AddSubgroup.mem_bot.mp hy)).elim
  · obtain ⟨hfirst, _, _, hmin⟩ := gsPrefix_next L B hB hL hHKZ hr h
    exact lt_of_lt_of_le (by linarith only [hfirst]) (hmin y hy hne)

/-- For any subspace inside the outer flag, the whole projected closed
ball lies in the perpendicular part of that flag. Only the second
projection of `y` is tested against the outer cut. -/
theorem gsPrefix_projected_ball (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hR : 0 ≤ R) {S : Submodule ℝ E}
    (hSU : S ≤ flag B (gsPrefix B R).val) :
    ∀ y ∈ projectedGroup L S, ‖y‖ ≤ R → y ∈ flag B (gsPrefix B R).val ⊓ Sᗮ := by
  intro y hy hyR
  let U := flag B (gsPrefix B R).val
  have hz : Uᗮ.starProjection y ∈ projectedGroup L U := project_mem_projectedGroup L hSU hy
  constructor
  · apply (projection_eq_zero_iff U y).mp
    by_contra hne
    exact (gsPrefix_separation L B hB hL hHKZ hR _ hz hne).not_ge
      ((Uᗮ.norm_starProjection_apply_le y).trans hyR)
  · change y ∈ projected L S at hy
    obtain ⟨x, _, rfl⟩ := hy
    exact Sᗮ.starProjection_apply_mem x

/-- The two computed cuts give the projected group and the containing
space for its closed outer ball, with exact integral rank and real
dimension. No ordering of the Gram–Schmidt lengths is assumed. -/
theorem gsPrefix_window (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hr : 0 < r) (hrR : r ≤ R) :
    let k := (gsPrefix B r).val
    let j := (gsPrefix B R).val
    let S := flag B k
    let U := flag B j
    let P := projectedGroup L S
    k ≤ j ∧ S ≤ U ∧ rank P = m - k ∧ DiscreteTopology P ∧
      (∀ y ∈ P, y ≠ 0 → r < ‖y‖) ∧
      (∀ y ∈ P, ‖y‖ ≤ R → y ∈ U ⊓ Sᗮ) ∧
      Module.finrank ℝ ↥(U ⊓ Sᗮ) = j - k := by
  have hkj := gsPrefix_mono B hr.le hrR
  have hjm := Nat.le_of_lt_succ (gsPrefix B R).isLt
  have hSU := flag_mono B hkj
  let _ := discrete_of_basis L B hB hL
  exact ⟨hkj, hSU, rank_projected_flag L B hB hL (hkj.trans hjm),
    projected_flag_discrete L B hB hL _, gsPrefix_separation L B hB hL hHKZ hr.le,
    gsPrefix_projected_ball L B hB hL hHKZ (hr.le.trans hrR) hSU,
    finrank_flag_window B hB hkj hjm⟩

/-- Every point of the projected closed ball has an integral lift supported
on the half-open interval of columns between the two cuts. No bound on
the length of this lift is needed. -/
theorem gsPrefix_window_coordinates (hB : Function.Injective B)
    (hL : (L : Set E) = lattice B) (hHKZ : TwoHKZ L B) (hr : 0 < r) (hrR : r ≤ R) :
    let k := (gsPrefix B r).val
    let j := (gsPrefix B R).val
    let S := flag B k
    ∀ y ∈ projectedGroup L S, ‖y‖ ≤ R →
      ∃ z : Fin m → ℤ, (∀ i, z i ≠ 0 → k ≤ i.val ∧ i.val < j) ∧
        Sᗮ.starProjection (B fun i => (z i : ℝ)) = y := by
  obtain ⟨_, hSU, _, _, _, hball, _⟩ := gsPrefix_window L B hB hL hHKZ hr hrR
  intro k j S y hy hnorm
  have hzero := (projection_eq_zero_iff (flag B j) y).mpr (hball y hy hnorm).1
  change y ∈ projected L (flag B k) at hy
  rw [projected_eq_suffix L B hB hL] at hy
  obtain ⟨z, hlo, rfl⟩ := hy
  rw [project_nested hSU] at hzero
  have hhi := (mem_flag_iff B hB j _).mp ((projection_eq_zero_iff _ _).mp hzero)
  refine ⟨z, fun i hi => ⟨le_of_not_gt fun hl => hi (hlo i hl), ?_⟩, rfl⟩
  exact lt_of_not_ge fun hj => hi (Int.cast_eq_zero.mp (hhi i hj))

section LightProjection

open CVP.GaussianMass

variable {n : ℕ} {a w : ℝ}

/-- At a cutoff of `c` widths the omitted fraction is at most `exp (-c²)`
when `c` bounds the rank and is at least one. The exterior may include
the sphere, which matters at the first excluded half-length. -/
private theorem retained_mass [DiscreteTopology L] (T : Submodule ℝ E)
    {c b : ℝ} (hw : 0 < w) (hc : 1 ≤ c) (hrank : (rank L : ℝ) ≤ c)
    (hout : ∀ x ∈ L, x ∉ T → c * w ≤ ‖x‖) (hb : Real.exp (-(c ^ 2)) ≤ b) :
    (1 - b) * mass (L : Set E) w ≤ mass (slice L T : Set E) w := by
  have hroot : Real.sqrt 2 ≤ Real.exp (1 / 2) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfactor : Real.exp (-Real.pi * c ^ 2 / 2) * Real.sqrt 2 ^ rank L ≤ b := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hroot (rank L))
      (Real.exp_pos _).le).trans (le_trans ?_ hb)
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    nlinarith only [hrank, mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg c),
      mul_le_mul_of_nonneg_left hc (zero_le_one.trans hc)]
  have ht := half_tail L hw ((c * w) ^ 2)
  have cancel : -Real.pi * (c * w) ^ 2 / (2 * w ^ 2) = -Real.pi * c ^ 2 / 2 := by field_simp
  rw [cancel] at ht
  have hm := finite_mass L hw
  have htail := (div_le_iff₀ (mass_pos hm)).mp (ht.trans hfactor)
  have hsub : (L : Set E) \ (T : Set E) ⊆ (L : Set E) ∩ {x | (c * w) ^ 2 ≤ ‖x‖ ^ 2} :=
    fun x hx => ⟨hx.1, pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hc) hw.le)
      (hout x hx.1 hx.2) 2⟩
  have h := mass_mono (hm.subset Set.inter_subset_left) hsub
  rw [mass_inter] at h
  change _ ≤ mass ((L : Set E) ∩ (T : Set E)) w
  linarith only [h.trans htail, mass_partition L (T : Set E) hm]

/-- A narrow Gaussian has total mass at most `6/5` if the nonzero points
are at least `2n` widths away. This also works for a rank-one group. -/
private theorem narrow_mass [DiscreteTopology L] (hn : 0 < n) (hrank : rank L ≤ n)
    (ha : 0 < a) (hsep : ∀ x ∈ L, x ≠ 0 → 2 * (n : ℝ) * a ≤ ‖x‖) :
    mass (L : Set E) a ≤ 6 / 5 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hrank' : (rank L : ℝ) ≤ n := by exact_mod_cast hrank
  have he : Real.exp (-((2 * (n : ℝ)) ^ 2)) ≤ 1 / 6 := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    calc
      (6 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith only [Real.exp_one_gt_d9]
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        norm_num
        nlinarith only [hn']
  have h := retained_mass L ⊥ ha (by linarith only [hn'] : 1 ≤ 2 * (n : ℝ))
    (by linarith only [hrank', hn']) hsep he
  have hzero : (slice L ⊥ : Set E) = {0} := by ext x; simp [slice]
  have hone : mass ({0} : Set E) a = 1 := by rw [mass, tsum_singleton]; simp [weight]
  rw [hzero, hone] at h
  linarith only [h]

/-- Compare the projected mass to the mass in the window at the narrow
width. Only the rank of the window enters the growth exponent. -/
private theorem light_of_width (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hr : 0 < r) (hrR : r ≤ R)
    (hn : 0 < n) (hd : m - (gsPrefix B r).val ≤ n)
    (hw : 0 < w) (hwR : (n : ℝ) * w ≤ R) (ha : 0 < a)
    (hsep : ∀ y ∈ projectedGroup L (flag B (gsPrefix B r).val), y ≠ 0 →
      2 * (n : ℝ) * a ≤ ‖y‖) :
    let k := (gsPrefix B r).val
    let j := (gsPrefix B R).val
    let P := projectedGroup L (flag B k)
    FiniteMass (P : Set E) w ∧ mass (P : Set E) w ≤ 2 * (max 1 (w / a)) ^ (j - k) := by
  intro k j P
  let W := flag B j ⊓ (flag B k)ᗮ
  let K := slice P W
  obtain ⟨hkj, _, hrank, hdisc, _, hball, _⟩ := gsPrefix_window L B hB hL hHKZ hr hrR
  let _ : DiscreteTopology P := hdisc
  let _ : DiscreteTopology K := slice_discrete P W
  have hrankP : rank P ≤ n := hrank.trans_le hd
  have hrankK : rank K = j - k :=
    rank_slice_window L B hB hL hkj (Nat.le_of_lt_succ (gsPrefix B R).isLt)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : Real.exp (-((n : ℝ) ^ 2)) ≤ 2 / 5 := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    have h := Real.exp_le_exp.mpr (show 1 ≤ (n : ℝ) ^ 2 by nlinarith only [hn'])
    linarith only [h, Real.exp_one_gt_d9]
  have hlarge : (1 - 2 / 5) * mass (P : Set E) w ≤ mass (K : Set E) w := by
    apply retained_mass P W hw hn' (by exact_mod_cast hrankP) _ he
    exact fun y hy hout => hwR.trans (le_of_not_ge fun h => hout (hball y hy h))
  have hsmall : mass (K : Set E) a ≤ 6 / 5 :=
    (mass_mono (finite_mass P ha) (show (K : Set E) ⊆ (P : Set E) from fun _ x => x.1)).trans
      (narrow_mass P hn hrankP ha hsep)
  have hg : mass (K : Set E) w ≤ (max 1 (w / a)) ^ (j - k) * mass (K : Set E) a := by
    rcases le_total a w with h | h
    · rw [max_eq_right ((one_le_div ha).mpr h), ← hrankK]
      exact growth K ha h
    · rw [max_eq_left ((div_le_one ha).mpr h), one_pow, one_mul]
      exact mass_increases K hw h
  have h := hlarge.trans (hg.trans (mul_le_mul_of_nonneg_left hsmall (by positivity)))
  exact ⟨finite_mass P hw, by linarith only [h]⟩

/-- A direct light-projection estimate for any rank budget covering the
suffix. A nonempty suffix uses the comparison width `r / (2n)`. Writing
the ratio as `2nw / r` also covers the zero budget without dividing by it. -/
theorem gsPrefix_light (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hr : 0 < r) (hrR : r ≤ R)
    (hd : m - (gsPrefix B r).val ≤ n)
    (hw : 0 < w) (hwR : (n : ℝ) * w ≤ R) :
    let k := (gsPrefix B r).val
    let j := (gsPrefix B R).val
    let P := projectedGroup L (flag B k)
    FiniteMass (P : Set E) w ∧
      mass (P : Set E) w ≤ 2 * (max 1 (2 * (n : ℝ) * w / r)) ^ (j - k) := by
  dsimp only
  rcases (Nat.le_of_lt_succ (gsPrefix B r).isLt).eq_or_lt with hk | hk
  · obtain ⟨hj, _, _, hf, hone⟩ := gsPrefix_full L B hB hL hr.le hrR hk w
    refine ⟨hf, ?_⟩
    rw [hone, hj, hk, Nat.sub_self, pow_zero, mul_one]
    norm_num
  have hn : 0 < n := (Nat.sub_pos_of_lt hk).trans_le hd
  rw [show 2 * (n : ℝ) * w / r = w / (r / (2 * (n : ℝ))) by
    rw [div_div_eq_mul_div, mul_comm w]]
  apply light_of_width L B hB hL hHKZ hr hrR hn hd hw hwR (by positivity)
  intro y hy hne
  rw [mul_div_cancel₀ _ (by positivity : 2 * (n : ℝ) ≠ 0)]
  exact (gsPrefix_separation L B hB hL hHKZ hr.le y hy hne).le

/-- At a proper cut one can replace `r / (2n)` by the strictly larger
`g / (4n)` in the mass bound. The maximum also covers `w < g / (4n)`. -/
theorem gsPrefix_light_next (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hr : 0 < r) (hrR : r ≤ R)
    (hk : (gsPrefix B r).val < m) (hd : m - (gsPrefix B r).val ≤ n)
    (hw : 0 < w) (hwR : (n : ℝ) * w ≤ R) :
    let k := (gsPrefix B r).val
    let j := (gsPrefix B R).val
    let P := projectedGroup L (flag B k)
    let g := ‖gramSchmidt ℝ (column B) ⟨k, hk⟩‖
    let a := g / (4 * (n : ℝ))
    FiniteMass (P : Set E) w ∧ mass (P : Set E) w ≤ 2 * (max 1 (w / a)) ^ (j - k) := by
  have hn : 0 < n := (Nat.sub_pos_of_lt hk).trans_le hd
  obtain ⟨_, ha, _, hsep, _⟩ := gsPrefix_next_width L B hB hL hHKZ hr hk hn
  exact light_of_width L B hB hL hHKZ hr hrR hn hd hw hwR ha hsep

end LightProjection

end CVPRelease.FlagWindow
