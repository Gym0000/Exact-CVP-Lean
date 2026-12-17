import ExactCVP.ReleaseShear
import ExactCVP.ReleaseShortRank
import ExactCVP.ReleaseTheta
import ExactCVP.ReleaseSlack

/-!
# Gram–Schmidt lengths and scalar normalizers at circular leaves

The cut is computed on the original columns at radius `q / N^4`. The first
fifteen blocks can grow, but start in the shorter prefix at radius `n * s`.
The remaining Gram–Schmidt vectors do not change under the shear.
-/

namespace CVPRelease.LeafWidth

open CVP.BinaryFiber CVP.CircleKeys CVP.FlagBasis
open InnerProductSpace GDD.Sampling
open ShortRank (gsPrefix)

variable {n ℓ i j d m : ℕ} {s : ℝ}

/-- The width obtained by averaging at every step is the prescribed leaf width. -/
theorem slack_r_eq (s : ℝ) (ℓ i : ℕ) :
    Slack.r s (24 * ℓ * i) = s * ((2 : ℝ) ^ ℓ) ^ (12 * i) := by
  rw [Slack.r, show 24 * ℓ * i = 2 * (ℓ * (12 * i)) by ring, pow_mul,
    Real.sq_sqrt (by norm_num), pow_mul, mul_comm]

/-- Even at the final level there have been at most `8 * ℓ * i` doublings
of any one of the first `15*d` columns. -/
theorem visits_factor_le (hj : j ≤ 24 * ℓ * i) (a : Fin (15*d)) :
    (2 : ℝ) ^ visits d j a ≤ ((2 : ℝ) ^ ℓ) ^ (8 * i) := by
  rw [← pow_mul]
  apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
  refine (visits_le d j a).trans ?_
  rw [show ℓ * (8 * i) = 8 * (ℓ * i) by ring]
  rw [Nat.mul_assoc] at hj
  omega

/-- The radius contains the short root scale. Both the enlarged initial
block and the unchanged suffix fit under the common bound `N * r`. -/
theorem scale_bounds (hn : 0 < n) (hℓ : 1 ≤ ℓ) (hN : 2 * (n : ℝ) ≤ 2 ^ ℓ)
    (hi : 1 ≤ i) (hs : 0 < s) :
    let N := (2 : ℝ) ^ ℓ
    let q := s * N ^ (12 * i)
    let r := q / N ^ 4
    (n : ℝ) * s ≤ r ∧
      N ^ (8 * i) * (2 * ((n : ℝ) * s)) ≤ q / (n : ℝ) ^ 2 ∧
      2 * r ≤ q / (n : ℝ) ^ 2 := by
  intro N q r
  have htwo : 2 ≤ N := le_self_pow₀ (by norm_num) (by omega : ℓ ≠ 0)
  have h₁ : 1 ≤ N := one_le_two.trans htwo
  have hpos : 0 < N := zero_lt_one.trans_le h₁
  have hnN : (n : ℝ) ≤ N := (le_mul_of_one_le_left (Nat.cast_nonneg n) one_le_two).trans hN
  have hr : s * N ^ (8 * i) ≤ r := by
    rw [show r = q / N ^ 4 from rfl, le_div_iff₀ (by positivity), mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by omega : 8 * i + 4 ≤ 12 * i)) hs.le
  have hr₀ : 0 ≤ r := le_trans (by positivity) hr
  have hwide : N * r ≤ q / (n : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      N * r * (n : ℝ) ^ 2 = r * (N * (n : ℝ) ^ 2) := by ring
      _ ≤ r * (N * N ^ 2) := by gcongr
      _ ≤ r * N ^ 4 := by
        rw [← pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by decide : 2 + 1 ≤ 4)) hr₀
      _ = q := div_mul_cancel₀ q (by positivity)
  refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right htwo hr₀).trans hwide⟩
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left
      (hnN.trans (le_self_pow₀ h₁ (by omega : 8 * i ≠ 0))) hs.le).trans hr
  · rw [show N ^ (8 * i) * (2 * ((n : ℝ) * s)) = 2 * n * (s * N ^ (8 * i)) by ring]
    exact (mul_le_mul hN hr (by positivity) hpos.le).trans hwide

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Increasing a nonnegative radius preserves all successful tests in the scan. -/
theorem gsPrefix_mono {p : ℕ} (B : (Fin p → ℝ) →ₗ[ℝ] E) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : (gsPrefix B x).val ≤ (gsPrefix B y).val := by
  obtain ⟨hk, hpass⟩ := (ShortRank.le_gsPrefix_iff B hx).mp le_rfl
  exact (ShortRank.le_gsPrefix_iff B (hx.trans hxy)).mpr
    ⟨hk, fun a ha => (hpass a ha).trans (mul_le_mul_of_nonneg_left hxy (by norm_num))⟩

variable (B : (Fin (15*d+m) → ℝ) →ₗ[ℝ] E) (M : Maps (15*d) m)

section Geometry

variable (hn : 0 < n) (hℓ : 1 ≤ ℓ) (hN : 2 * (n : ℝ) ≤ 2 ^ ℓ) (hi : 1 ≤ i)
    (hs : 0 < s) (hshort : 15*d ≤ (gsPrefix B ((n : ℝ) * s)).val)
include hn hℓ hN hi hs hshort

/-- The leaf cut in the root basis includes every coordinate affected by doubling. -/
theorem le_leaf_cut :
    let N := (2 : ℝ) ^ ℓ
    let q := s * N ^ (12 * i)
    15*d ≤ (gsPrefix B (q / N ^ 4)).val :=
  hshort.trans (gsPrefix_mono B (by positivity) (scale_bounds hn hℓ hN hi hs).1)

/-- At any level up to the leaf the actual transformed columns satisfy the
length bound on the root cut. No independence assumption is needed here. -/
theorem level_gs_le (hj : j ≤ 24 * ℓ * i) :
    let N := (2 : ℝ) ^ ℓ
    let q := s * N ^ (12 * i)
    let r := q / N ^ 4
    ∀ a : Fin (15*d+m), a.val < (gsPrefix B r).val →
      ‖gramSchmidt ℝ (column (transform B (Shear.T M j))) a‖ ≤ q / (n : ℝ) ^ 2 := by
  intro N q r a ha
  obtain ⟨hr, hleft, hright⟩ := scale_bounds hn hℓ hN hi hs
  rw [Shear.gramSchmidt_transform]
  cases a using Fin.addCases with
  | left b =>
    have hroot := ((ShortRank.le_gsPrefix_iff B (by positivity :
      0 ≤ (n : ℝ) * s)).mp hshort).2 (b.castAdd m) b.isLt
    simp only [Shear.order, finSumFinEquiv_symm_apply_castAdd, factor, Sum.elim_inl,
      Int.cast_pow, Int.cast_ofNat, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity :
        (0 : ℝ) < 2 ^ visits d j b)]
    exact (mul_le_mul (visits_factor_le hj b) hroot (norm_nonneg _) (by positivity)).trans hleft
  | right b =>
    have hr₀ : 0 ≤ r := le_trans (by positivity) hr
    have hroot := ((ShortRank.le_gsPrefix_iff B hr₀).mp le_rfl).2 (b.natAdd (15*d)) ha
    simpa [Shear.order, factor] using hroot.trans hright

/-- The terminal matrix uses all `24 * ℓ * i` circular steps. -/
theorem leaf_gs_le :
    let N := (2 : ℝ) ^ ℓ
    let J := 24 * ℓ * i
    let q := s * N ^ (12 * i)
    let r := q / N ^ 4
    ∀ a : Fin (15*d+m), a.val < (gsPrefix B r).val →
      ‖gramSchmidt ℝ (column (transform B (Shear.T M J))) a‖ ≤ q / (n : ℝ) ^ 2 :=
  level_gs_le B M hn hℓ hN hi hs hshort le_rfl

/-- Every level has the same projection as the original basis at the leaf
cut. This holds pointwise on real inputs as well as on shifted lattices,
using each basis's own projection operator. -/
theorem level_project_eq (j : ℕ) :
    let N := (2 : ℝ) ^ ℓ
    let q := s * N ^ (12 * i)
    let k := (gsPrefix B (q / N ^ 4)).val
    let C := transform B (Shear.T M j)
    Shear.project C k = Shear.project B k ∧
      (∀ (v : Fin (15*d+m) → ℝ) (y : E),
        Shear.project C k (C v - y) = Shear.project B k (B v - y)) ∧
      ∀ y : E, Shear.project C k '' ((fun x => x - y) '' lattice C) =
        Shear.project B k '' ((fun x => x - y) '' lattice B) := by
  intro N q k C
  have hk : 15*d ≤ k := le_leaf_cut B hn hℓ hN hi hs hshort
  have hproj : Shear.project C k = Shear.project B k := Shear.project_transform B M j k
  refine ⟨hproj, ?_, Shear.project_shifted B M j hk⟩
  intro v y
  rw [hproj, map_sub, map_sub, Shear.project_transform_apply B M j hk v]

/-- Two arbitrary binary lifts and two arbitrary depths give identical sets
of projected points for every common shift. -/
theorem projected_shift_eq (M' : Maps (15*d) m) (j j' : ℕ) (y : E) :
    let N := (2 : ℝ) ^ ℓ
    let q := s * N ^ (12 * i)
    let k := (gsPrefix B (q / N ^ 4)).val
    let C := transform B (Shear.T M j)
    let C' := transform B (Shear.T M' j')
    (fun x => Shear.project C k (x - y)) '' lattice C =
      (fun x => Shear.project C' k (x - y)) '' lattice C' := by
  have h := (level_project_eq B M hn hℓ hN hi hs hshort j).2.2 y
  have h' := (level_project_eq B M' hn hℓ hN hi hs hshort j').2.2 y
  simpa only [Set.image_image] using h.trans h'.symm

end Geometry

/-- Independence is needed only to make the Gram–Schmidt denominators
strictly positive. This holds for every column, even outside the cut. -/
theorem level_gs_pos (hB : Function.Injective B) (j : ℕ) (a : Fin (15*d+m)) :
    0 < ‖gramSchmidt ℝ (column (transform B (Shear.T M j))) a‖ :=
  norm_pos_iff.mpr (gramSchmidt_ne_zero a
    (ShortRank.columns_independent _ (Shear.transform_T_injective B M j hB)))

section Normalizers

variable (hB : Function.Injective B) (hn : 4 ≤ n) (hℓ : 1 ≤ ℓ)
    (hN : 2 * (n : ℝ) ≤ 2 ^ ℓ) (hi : 1 ≤ i) (hs : 0 < s)
    (hshort : 15*d ≤ (gsPrefix B ((n : ℝ) * s)).val)
include hB hn hℓ hN hi hs hshort

/-- The scalar width determined by a leaf column is at least `n²`. -/
theorem leaf_ratio_ge :
    let N := (2 : ℝ) ^ ℓ
    let J := 24 * ℓ * i
    let q := s * N ^ (12 * i)
    let r := q / N ^ 4
    ∀ a : Fin (15*d+m), a.val < (gsPrefix B r).val →
      (n : ℝ) ^ 2 ≤ q / ‖gramSchmidt ℝ (column (transform B (Shear.T M J))) a‖ := by
  intro N J q r a ha
  have hn₀ : 0 < n := by omega
  rw [le_div_iff₀ (level_gs_pos B M hB J a), mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (leaf_gs_le B M hn₀ hℓ hN hi hs hshort a ha)

variable (hm : 15*d+m ≤ n)
include hm

/-- Two-sided bounds for the product of normalized scalar masses. Centers
are specified only on the computed prefix, with no extension required. -/
theorem leaf_prod_scalarTheta_div_bounds :
    let N := (2 : ℝ) ^ ℓ
    let J := 24 * ℓ * i
    let q := s * N ^ (12 * i)
    let k := gsPrefix B (q / N ^ 4)
    let C := transform B (Shear.T M J)
    let w := fun a : Fin k.val =>
      q / ‖gramSchmidt ℝ (column C) (Fin.castLE (Nat.le_of_lt_succ k.isLt) a)‖
    ∀ c : Fin k.val → ℝ,
      1 - 2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n ^ 3) ≤ (∏ a, scalarTheta (w a) (c a) / w a) ∧
      (∏ a, scalarTheta (w a) (c a) / w a) ≤ 1 + 2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n ^ 3) := by
  intro N J q k C w c
  have hk := Nat.le_of_lt_succ k.isLt
  refine Theta.prod_scalarTheta_div_bounds hn Finset.univ ?_ (s := w) ?_ c
  · rw [Finset.card_univ, Fintype.card_fin]
    exact hk.trans hm
  · intro a _
    exact leaf_ratio_ge B M hB hn hℓ hN hi hs hshort (Fin.castLE hk a) a.isLt

/-- Version in the original numbering, for centers indexed by all columns. -/
theorem leaf_prod_scalarTheta_div_bounds_filter (c : Fin (15*d+m) → ℝ) :
    let N := (2 : ℝ) ^ ℓ
    let J := 24 * ℓ * i
    let q := s * N ^ (12 * i)
    let k := (gsPrefix B (q / N ^ 4)).val
    let C := transform B (Shear.T M J)
    let w := fun a => q / ‖gramSchmidt ℝ (column C) a‖
    let t := Finset.univ.filter fun a : Fin (15*d+m) => a.val < k
    1 - 2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n ^ 3) ≤ (∏ a ∈ t, scalarTheta (w a) (c a) / w a) ∧
    (∏ a ∈ t, scalarTheta (w a) (c a) / w a) ≤ 1 + 2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n ^ 3) := by
  intro N J q k C w t
  refine Theta.prod_scalarTheta_div_bounds hn t ?_ (s := w) ?_ c
  · exact (Finset.card_le_univ t).trans ((Fintype.card_fin _).trans_le hm)
  · intro a ha
    exact leaf_ratio_ge B M hB hn hℓ hN hi hs hshort a (Finset.mem_filter.mp ha).2

end Normalizers

/-- At an empty cut the normalized product is exactly one, also when the
input has columns and the first one failed the test. -/
theorem leaf_prod_eq_one_of_cut_zero (j : ℕ) (q : ℝ) {r : ℝ}
    (hk : (gsPrefix B r).val = 0) :
    let k := gsPrefix B r
    let C := transform B (Shear.T M j)
    let w := fun a : Fin k.val =>
      q / ‖gramSchmidt ℝ (column C) (Fin.castLE (Nat.le_of_lt_succ k.isLt) a)‖
    ∀ c : Fin k.val → ℝ, (∏ a, scalarTheta (w a) (c a) / w a) = 1 := by
  intro k C w c
  have ht : (Finset.univ : Finset (Fin k.val)) = ∅ := by
    rw [← Finset.card_eq_zero, Finset.card_univ, Fintype.card_fin]
    exact hk
  rw [ht, Finset.prod_empty]

/-- In the auxiliary case there are no doubled columns or shear entries. -/
theorem level_basis_aux (B₀ : (Fin (15*0+m) → ℝ) →ₗ[ℝ] E) (M₀ : Maps (15*0) m) (j : ℕ) :
    transform B₀ (Shear.T M₀ j) = B₀ := by
  rw [Shear.T_aux, transform_one]

/-- Full leaf statement with the dyadic size comparison in natural numbers.
The same terminal matrix supplies the integer basis, the lengths, the
shifted projection and every scalar width in the product. -/
theorem leaf_width (hB : Function.Injective B) (hn : 4 ≤ n) (hm : 15*d+m ≤ n)
    (hℓ : 1 ≤ ℓ) (hN : 2 * n ≤ 2 ^ ℓ) (hi : 1 ≤ i) (hs : 0 < s)
    (hshort : 15*d ≤ (gsPrefix B ((n : ℝ) * s)).val) :
    let N := (2 : ℝ) ^ ℓ
    let J := 24 * ℓ * i
    let q := s * N ^ (12 * i)
    let r := q / N ^ 4
    let k := gsPrefix B r
    let C := transform B (Shear.T M J)
    let g := fun a => ‖gramSchmidt ℝ (column C) a‖
    let w := fun a : Fin k.val => q / g (Fin.castLE (Nat.le_of_lt_succ k.isLt) a)
    Slack.r s J = q ∧ 15*d ≤ k.val ∧ k.val ≤ n ∧
      Function.Injective C ∧
      (∀ a, (Shear.ambientBasis M J B hB a : E) = column C a) ∧
      (∀ a : Fin (15*d+m), a.val < k.val →
        0 < g a ∧ g a ≤ q / (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ q / g a) ∧
      (∀ y : E, Shear.project C k.val '' ((fun x => x - y) '' lattice C) =
        Shear.project B k.val '' ((fun x => x - y) '' lattice B)) ∧
      ∀ c : Fin k.val → ℝ,
        1 - 2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n ^ 3) ≤ (∏ a, scalarTheta (w a) (c a) / w a) ∧
        (∏ a, scalarTheta (w a) (c a) / w a) ≤ 1 + 2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n ^ 3) := by
  intro N J q r k C g w
  have hn₀ : 0 < n := by omega
  have hN' : 2 * (n : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast hN
  exact ⟨slack_r_eq s ℓ i, le_leaf_cut B hn₀ hℓ hN' hi hs hshort,
    (Nat.le_of_lt_succ k.isLt).trans hm, Shear.transform_T_injective B M J hB,
    Shear.ambientBasis_apply M J B hB,
    fun a ha => ⟨level_gs_pos B M hB J a, leaf_gs_le B M hn₀ hℓ hN' hi hs hshort a ha,
      leaf_ratio_ge B M hB hn hℓ hN' hi hs hshort a ha⟩,
    (level_project_eq B M hn₀ hℓ hN' hi hs hshort J).2.2,
    leaf_prod_scalarTheta_div_bounds B M hB hn hℓ hN' hi hs hshort hm⟩

end CVPRelease.LeafWidth
