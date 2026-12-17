module

public import CVP.GaussianMass
public import CVP.GaussianProduct
public import CVP.ParityMassInterpolation
public import CVP.ParityMassThirds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Gaussian class bounds for arbitrary discrete subgroups

These statements use the intrinsic integral rank, including rank zero.
No spanning, choice of representatives, summability or analytic estimates
are required from the caller. All translates use their own squared minimum.
-/

@[expose] public section
noncomputable section
namespace CVP.ParityMass.Discrete

open CVP.RankGap

variable {E : Type*} [NormedAddCommGroup E] (K : AddSubgroup E) {s : ℝ}

abbrev rank := Module.finrank ℤ (AddSubgroup.toIntSubmodule K)

/-- Each coordinate provides one binary digit, also for the empty basis. -/
abbrev Tag := Fin (rank K) → Fin 2

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology K]

def representative : Tag K → K := digits (GaussianMass.coords K) 2

theorem representatives : Representatives 2 (representative K) :=
  digits_representatives _ (by decide)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology K] in
theorem card_tags : Fintype.card (Tag K) = 2 ^ rank K := by
  change Fintype.card (Fin (rank K) → Fin 2) = _
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

theorem converges (hs : 0 < s) (x : E) (D : ℝ) : Converges K x D s :=
  summable_energy (GaussianMass.summable K hs x) D

theorem attained (x : E) : ∃ i : K, ‖x+i‖^2 = offset K x := by
  obtain ⟨i, hi⟩ := GaussianMass.nearest K x
  exact ⟨i, (offset_eq K x i fun j => pow_le_pow_left₀ (norm_nonneg _) (hi j) _).symm⟩

/-- This offset can also be the minimum of a larger ambient translate. -/
theorem square (hs : 0 < s) (x : E) (D : ℝ) :
    bucket K x D (Real.sqrt 2 * s) ^ 2 =
      ∑' f : K, weight s (f:E) * bucket K (x-f) D s := by
  apply bucket_square
  simpa only [AddSubgroup.coe_zero, add_zero] using
    bucket_summable (converges K (by positivity : 0 < Real.sqrt 2 * s) x D) 0

theorem class_upper (hs : 0 < s) (x : E) (D : ℝ) (hD : ∀ i : K, D ≤ ‖x+i‖^2) :
    bucket K x D (Real.sqrt 2 * s) ≤ mass (K : Set E) s := by
  simpa only [AddSubgroup.coe_zero, add_zero] using
    bucket_le_mass (converges K (by positivity : 0 < Real.sqrt 2 * s) x D) hD 0

/-- Uniform upper bound for a class in an arbitrary subgroup of the
original lattice, normalized using the original minimum. -/
theorem class_upper_of_le {L : AddSubgroup E} (h : K ≤ L) (hs : 0 < s) (x : E) :
    bucket K x (offset L x) (Real.sqrt 2 * s) ≤ mass (K : Set E) s :=
  class_upper K hs x _ fun i => offset_le L x ⟨i, h i.property⟩

theorem class_tail (hs : 0 < s) (x : E) (i : K) (δ : ℝ)
    (far : ∀ k : K, δ ≤ ‖x+i+(2:ℝ) • (k:E)‖^2 - offset K x) :
    bucket K (x+i) (offset K x) s ≤
      Real.exp (-Real.pi * δ / (2*s^2)) * mass (K : Set E) s :=
  bucket_tail (converges K (by positivity) x _) (offset_le K x) i δ far

theorem parity (hs : 0 < s) (x : E) :
    1 ≤ ratio K x s ∧ ratio K x s ≤ (2:ℝ) ^ rank K :=
  normalized_le_two_pow (GaussianMass.coords K)
    (converges K (by positivity) x _) (offset_le K x) (attained K x)

theorem thirds (hs : 0 < s) (x : E) :
    ∑ i, ratio K (halfPoint x (representative K i)) s ≤ (3:ℝ) ^ rank K :=
  half_ratio_le_three_pow (GaussianMass.coords K) fun _ => GaussianMass.summable K hs _

/-- The square identity and the inequality hold for the same width. -/
theorem centered_interpolation (hs : 0 < s) :
    mass (K : Set E) (s / Real.sqrt 2) ^ 2 =
        ∑ i, bucket K (representative K i) 0 s ^ 2 ∧
    mass (K : Set E) (s / Real.sqrt 2) ^ 2 ≤
        mass (K : Set E) s * mass (K : Set E) (s/2) :=
  ⟨centered_square (representatives K) (GaussianMass.finite_mass K hs),
    interpolation (representatives K) (GaussianMass.finite_mass K hs)
      (GaussianMass.centered K (by positivity))⟩

/-- The centered mass grows by at most the number of parity classes
when the width doubles. -/
theorem doubling (hs : 0 < s) :
    1 ≤ mass (K : Set E) s / mass (K : Set E) (s/2) ∧
    mass (K : Set E) s / mass (K : Set E) (s/2) ≤ (2:ℝ) ^ rank K := by
  have half : 0 < s/2 := by positivity
  have hp := mass_pos (GaussianMass.finite_mass K half)
  rw [le_div_iff₀ hp, one_mul, div_le_iff₀ hp]
  constructor
  · exact Summable.tsum_le_tsum (fun k => weight_mono half (by linarith) (k:E))
      (GaussianMass.finite_mass K half) (GaussianMass.finite_mass K hs)
  · have eq := parity_partition (representatives K)
      (centered_converges (GaussianMass.finite_mass K hs))
    simp only [relative_zero, zero_add] at eq
    rw [eq]
    calc
      _ ≤ ∑ _i : Tag K, mass (K : Set E) (s/2) := Finset.sum_le_sum fun i _ =>
        (bucket_eq_shifted ..).trans_le (GaussianMass.centered K half _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_tags, nsmul_eq_mul]; norm_cast

theorem log_doubling (hs : 0 < s) :
    0 ≤ Real.logb 2 (mass (K : Set E) s / mass (K : Set E) (s/2)) ∧
    Real.logb 2 (mass (K : Set E) s / mass (K : Set E) (s/2)) ≤ rank K := by
  obtain ⟨lo, hi⟩ := doubling K hs
  have hb : (1:ℝ) < 2 := by norm_num
  refine ⟨Real.logb_nonneg hb lo, (Real.logb_le_logb_of_le hb (zero_lt_one.trans_le lo) hi).trans_eq ?_⟩
  rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]

open scoped Classical

/-- A tag is near when at least one occurrence in that class is within
the squared-distance tolerance. No explicit enumeration is used here. -/
def near (x : E) (δ : ℝ) : Finset (Tag K) :=
  Finset.univ.filter fun i => ∃ k : K,
    ‖x + representative K i + (2:ℝ) • (k:E)‖^2 ≤ offset K x + δ

theorem near_bound (hs : 0 < s) (x : E) (δ : ℝ) :
    ratio K x s ≤ (near K x δ).card +
      ((2:ℝ) ^ rank K - (near K x δ).card) * Real.exp (-Real.pi * δ / (2*s^2)) := by
  have far (i : Tag K) (hi : i ∉ near K x δ) (k : K) :
      δ ≤ ‖x + representative K i + (2:ℝ) • (k:E)‖^2 - offset K x := by
    by_contra! h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, by linarith only [h]⟩)
  have h := normalized_split (representatives K) (converges K (by positivity : 0 < Real.sqrt 2 * s) x _)
    (offset_le K x) (near K x δ) δ far
  rw [card_tags, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

/-- The number of large half-lattice translates is controlled without
any assumption about the other translates. -/
theorem heavy_count (hs : 0 < s) (x : E) (b : ℝ) (heavy : Finset (Tag K))
    (hh : ∀ i ∈ heavy, b ≤ ratio K (halfPoint x (representative K i)) s) :
    (heavy.card:ℝ) * b ≤ (3:ℝ) ^ rank K := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply (Finset.sum_le_sum hh).trans
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_)
    (thirds K hs x)
  exact fun _ _ _ => zero_le_one.trans (parity K hs _).1

end CVP.ParityMass.Discrete
