import CVP.NetMass
import CVP.ParityMassDiscrete

/-!
# Centered mass retained by the root neighborhood

At half width the Gaussian exponent is four times the exponent at full
width. Outside the closed cutoff this saves nineteen powers of R against
the full-width mass. The comparison with the target uses another factor
of 1/R, giving a tail of at most W_s / R^20 in the lower bound.
-/

noncomputable section
namespace CVPRelease.Neighborhood

open CVP CVP.RankGap CVP.NetMass

variable {E : Type*} [NormedAddCommGroup E] (L : AddSubgroup E)
    {s : ℝ} {d : ℕ}

/-- The allowed half-displacements. Points on the boundary are retained. -/
def moves (s : ℝ) (d : ℕ) : Set L :=
  {z | Q s (z : E) ≤ 19 * d / 3}

theorem mem_moves_iff {z : L} :
    z ∈ moves L s d ↔ Q s (z : E) ≤ 19 * d / 3 := Iff.rfl

theorem neg_mem_moves_iff (z : L) : -z ∈ moves L s d ↔ z ∈ moves L s d := by
  simp only [mem_moves_iff, AddSubgroup.coe_neg, Q, norm_neg]

theorem zero_mem_moves (s : ℝ) (d : ℕ) : (0 : L) ∈ moves L s d := by
  rw [mem_moves_iff]
  simp only [AddSubgroup.coe_zero, Q, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_div]
  positivity

theorem Q_half (s : ℝ) (z : E) : Q (s / 2) z = 4 * Q s z := by
  unfold Q
  ring

/-- The raw half-width weight saves one power of two for every third
of a unit of full-width exponent. -/
theorem weight_half_le {z : E} {k : ℕ} (hz : (k : ℝ) * d / 3 ≤ Q s z) :
    weight (s / 2) z ≤ weight s z / ((2 : ℝ)^d)^k := by
  rw [le_div_iff₀ (by positivity), weight_eq, weight_eq, ← pow_mul, ← Real.rpow_natCast,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Q_half]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith only [hz]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem moves_finite (hs : 0 < s) (d : ℕ) : (moves L s d).Finite := by
  apply (centers_finite L hs d).subset
  intro z hz
  change Q s (z : E) ≤ 8 * d
  linarith only [(mem_moves_iff L).mp hz, Nat.cast_nonneg (α := ℝ) d]

/-- Sum the comparison over an arbitrary region outside a cutoff.
Both Gaussian series converge even if the region is infinite. -/
theorem half_tail_le (hs : 0 < s) (A : Set L) {k : ℕ}
    (far : ∀ z ∈ A, (k : ℝ) * d / 3 ≤ Q s (z : E)) :
    (∑' z : A, weight (s / 2) (z.val : E)) ≤ mass (L : Set E) s / ((2 : ℝ)^d)^k := by
  have hn : Summable fun z : L => weight (s / 2) (z : E) :=
    GaussianMass.finite_mass L (half_pos hs)
  have hw : Summable fun z : L => weight s (z : E) := GaussianMass.finite_mass L hs
  unfold mass
  rw [← tsum_div_const]
  exact Summable.tsum_le_tsum_of_inj (fun z : A => z.val) Subtype.val_injective
    (fun _ _ => div_nonneg (weight_pos ..).le (by positivity))
    (fun z => weight_half_le (far _ z.property)) (hn.subtype _) (hw.div_const _)

/-- The tail of the centered Gaussian before the target energy is included. -/
theorem raw_tail (hs : 0 < s) (d : ℕ) :
    (∑' z : ↥(moves L s d)ᶜ, weight (s / 2) (z.val : E)) ≤
      mass (L : Set E) s / ((2 : ℝ)^d)^19 := by
  apply half_tail_le L hs
  intro z hz
  rw [Set.mem_compl_iff, mem_moves_iff] at hz
  exact_mod_cast (not_le.mp hz).le

/-- Tail of the lower comparison sum used for a target of excess at most d. -/
theorem comparison_tail (hs : 0 < s) (d : ℕ) :
    (∑' z : ↥(moves L s d)ᶜ, weight (s / 2) (z.val : E) / (2 : ℝ)^d) ≤
      ((2 : ℝ)^d)^(-20 : ℤ) * mass (L : Set E) s := by
  rw [tsum_div_const]
  refine (div_le_div_of_nonneg_right (raw_tail L hs d) (by positivity)).trans_eq ?_
  rw [div_div, ← pow_succ, zpow_neg, zpow_ofNat, mul_comm, div_eq_mul_inv]

/-- The doubling bound pays for the omitted terms even at d = 1. -/
theorem comparison_tail_small (hs : 0 < s) (hd : 1 ≤ d)
    (hr : mass (L : Set E) s / mass (L : Set E) (s / 2) ≤ ((2 : ℝ)^d)^17) :
    (∑' z : ↥(moves L s d)ᶜ, weight (s / 2) (z.val : E) / (2 : ℝ)^d) ≤
      mass (L : Set E) (s / 2) / (4 * (2 : ℝ)^d) := by
  have hp := mass_pos (GaussianMass.finite_mass L (half_pos hs))
  have hR : (2 : ℝ) ≤ 2^d := le_self_pow₀ (by norm_num) (by omega)
  have hsq : (4 : ℝ) ≤ ((2 : ℝ)^d)^2 := by
    exact (show (4 : ℝ) ≤ 2^2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hR 2)
  rw [div_le_iff₀ hp] at hr
  refine (comparison_tail L hs d).trans ?_
  rw [zpow_neg, zpow_ofNat, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 4 * (2 : ℝ)^d)
    _ = mass (L : Set E) (s / 2) * ((2 : ℝ)^d)^18 * 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

/-- Three quarters of the entire comparison mass remain in the closed region. -/
theorem retained_comparison (hs : 0 < s) (hd : 1 ≤ d)
    (hr : mass (L : Set E) s / mass (L : Set E) (s / 2) ≤ ((2 : ℝ)^d)^17) :
    3 * (mass (L : Set E) (s / 2) / (4 * (2 : ℝ)^d)) ≤
      ∑' z : moves L s d, weight (s / 2) (z.val : E) / (2 : ℝ)^d := by
  have hn : Summable fun z : L => weight (s / 2) (z : E) :=
    GaussianMass.finite_mass L (half_pos hs)
  have split := (hn.div_const ((2 : ℝ)^d)).tsum_subtype_add_tsum_subtype_compl (moves L s d)
  rw [tsum_div_const (f := fun z : L => weight (s / 2) (z : E))] at split
  have total : mass (L : Set E) (s / 2) / (2 : ℝ)^d =
      4 * (mass (L : Set E) (s / 2) / (4 * (2 : ℝ)^d)) := by ring
  linarith only [split.trans total, comparison_tail_small L hs hd hr]

end CVPRelease.Neighborhood
