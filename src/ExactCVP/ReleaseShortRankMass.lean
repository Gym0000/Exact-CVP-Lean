import CVP.GaussianGrowth
import CVP.ParityMassDiscrete
import CVP.FlagBasis
import Mathlib

/-!
# The strict Gaussian cutoff and integral rank saving

The tail at radius `n * s` costs strictly less than one binary digit.
Doubling on the intersection is governed by the dimension of the chosen
space, even if the intersection does not span that space.
-/

noncomputable section

namespace CVPRelease.ShortRank

open CVP.RankGap CVP.GaussianMass
open CVP.ParityMass.Discrete (rank rank_eq_span doubling)
open Module

/-- A convenient strict bound for the numerical factor in the half-exponent tail. -/
theorem half_tail_factor {r n : ℕ} (hr : r ≤ n) (hn : 4 ≤ n) :
    Real.exp (-Real.pi * (n : ℝ) ^ 2 / 2) * Real.sqrt 2 ^ r < 1 / 2 := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (r : ℝ) ≤ n := by exact_mod_cast hr
  have he : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hroot : Real.sqrt 2 ≤ Real.exp 1 :=
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩ : Real.sqrt 2 ≤ 2).trans he
  calc
    _ ≤ Real.exp (-Real.pi * (n : ℝ) ^ 2 / 2) * Real.exp 1 ^ r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hroot r) (Real.exp_pos _).le
    _ < Real.exp (-1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_exp]
      nlinarith only [mul_le_mul_of_nonneg_right Real.two_le_pi (sq_nonneg (n : ℝ)),
        hr', hn', sq_nonneg ((n : ℝ) - 2)]
    _ ≤ 1 / 2 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) he

variable {E : Type*} [NormedAddCommGroup E] (L : AddSubgroup E)
    {n k d : ℕ} {s : ℝ}

/-- Restricting the index type counts each point of the intersection once. -/
theorem mass_inter (X : Set E) (s : ℝ) :
    mass ((L : Set E) ∩ X) s = ∑' i : {x : L // (x : E) ∈ X}, weight s (i.val : E) := by
  let e : ↥((L : Set E) ∩ X) ≃ {x : L // (x : E) ∈ X} :=
    ⟨fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩,
     fun x => ⟨x.val, x.val.property, x.property⟩, fun _ => rfl, fun _ => rfl⟩
  exact e.tsum_eq fun i => weight s (i.val : E)

/-- Partition the original sum without counting points on the boundary twice. -/
theorem mass_partition (X : Set E) (h : FiniteMass (L : Set E) s) :
    mass ((L : Set E) ∩ X) s + mass ((L : Set E) \ X) s = mass (L : Set E) s := by
  have hw : Summable (fun x : L => weight s (x : E)) := h
  rw [Set.sdiff_eq, mass_inter, mass_inter]
  exact hw.tsum_subtype_add_tsum_subtype_compl {x : L | (x : E) ∈ X}

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]
    (S : Submodule ℝ E)

/-- Even the closed exterior, which includes the sphere, has strictly less
than half the total mass. The exponent uses the intrinsic rank of `L`. -/
theorem exterior_mass_lt_half (hr : rank L ≤ n) (hn : 4 ≤ n) (hs : 0 < s) :
    mass ((L : Set E) ∩ {x | (n : ℝ) * s ≤ ‖x‖}) s < mass (L : Set E) s / 2 := by
  have ht := half_tail L hs (((n : ℝ) * s) ^ 2)
  have cancel : -Real.pi * ((n : ℝ) * s) ^ 2 / (2 * s ^ 2) =
      -Real.pi * (n : ℝ) ^ 2 / 2 := by field_simp
  rw [cancel] at ht
  have h := (div_lt_iff₀ (mass_pos (finite_mass L hs))).mp
    (ht.trans_lt (half_tail_factor hr hn))
  let X : Set E := {x | ((n : ℝ) * s) ^ 2 ≤ ‖x‖ ^ 2}
  have hX : FiniteMass ((L : Set E) ∩ X) s :=
    (finite_mass L hs).subset Set.inter_subset_left
  refine lt_of_le_of_lt (mass_mono hX ?_) ?_
  · exact fun _ hx => ⟨hx.1, pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) * s) hx.2 2⟩
  rw [mass_inter, ← one_div_mul_eq_div]
  exact h

/-- Any subspace containing the small ball discards less than half the mass. -/
theorem outside_mass_lt_half (hr : rank L ≤ n) (hn : 4 ≤ n) (hs : 0 < s)
    (hball : ∀ x ∈ L, ‖x‖ ≤ (n : ℝ) * s → x ∈ S) :
    mass ((L : Set E) \ (S : Set E)) s < mass (L : Set E) s / 2 := by
  refine lt_of_le_of_lt (mass_mono ((finite_mass L hs).subset Set.inter_subset_left) ?_)
    (exterior_mass_lt_half L hr hn hs)
  exact fun x hx => ⟨hx.1, (lt_of_not_ge (fun h => hx.2 (hball x hx.1 h))).le⟩

/-- A strict lower bound on the mass retained by the saturated slice. -/
theorem half_lt_slice_mass (hr : rank L ≤ n) (hn : 4 ≤ n) (hs : 0 < s)
    (hball : ∀ x ∈ L, ‖x‖ ≤ (n : ℝ) * s → x ∈ S) :
    mass (L : Set E) s / 2 < mass (slice L S : Set E) s := by
  change _ < mass ((L : Set E) ∩ (S : Set E)) s
  linarith only [mass_partition L (S : Set E) (finite_mass L hs),
    outside_mass_lt_half L S hr hn hs hball]

omit [FiniteDimensional ℝ E] in
theorem slice_discrete : DiscreteTopology (slice L S) :=
  DiscreteTopology.of_subset (s := (L : Set E)) (t := (slice L S : Set E))
    inferInstance (fun _ hx => hx.1)

/-- The real subspace can be larger than the span of its lattice points. -/
theorem rank_slice_le : rank (slice L S) ≤ finrank ℝ S := by
  let _ := slice_discrete L S
  rw [rank_eq_span]
  exact Submodule.finrank_mono (Submodule.span_le.mpr fun _ hx => hx.2)

/-- Intrinsic doubling for the slice, bounded in terms of the containing dimension. -/
theorem slice_doubling (hs : 0 < s) :
    mass (slice L S : Set E) s / mass (slice L S : Set E) (s / 2) ≤
      (2 : ℝ) ^ finrank ℝ S := by
  let _ := slice_discrete L S
  exact (doubling (slice L S) hs).2.trans
    (pow_le_pow_right₀ (by norm_num) (rank_slice_le L S))

/-- The strict tail bound loses less than one unit in the logarithm. -/
theorem logRatio_lt_rank_slice_succ (hr : rank L ≤ n) (hn : 4 ≤ n) (hs : 0 < s)
    (hball : ∀ x ∈ L, ‖x‖ ≤ (n : ℝ) * s → x ∈ S) :
    logRatio L s < ((rank (slice L S) + 1 : ℕ) : ℝ) := by
  let _ := slice_discrete L S
  have ph := mass_pos (finite_mass L (half_pos hs))
  have ps := mass_pos (finite_mass L hs)
  have sub : (slice L S : Set E) ⊆ (L : Set E) := fun _ hx => hx.1
  have dh := mass_mono (finite_mass L (half_pos hs)) sub
  have db := (div_le_iff₀ (mass_pos (finite_mass (slice L S) (half_pos hs)))).mp
    (doubling (slice L S) hs).2
  rw [logRatio, Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (div_pos ps ph),
    Real.rpow_natCast, div_lt_iff₀ ph, pow_succ', mul_assoc]
  apply (div_lt_iff₀' (by norm_num : (0 : ℝ) < 2)).mp
  exact (half_lt_slice_mass L S hr hn hs hball).trans_le
    (db.trans (mul_le_mul_of_nonneg_left dh (by positivity)))

/-- Every integral lower bound for the log ratio is retained in the slice. -/
theorem le_rank_slice {m : ℕ} (hr : rank L ≤ n) (hn : 4 ≤ n) (hs : 0 < s)
    (hball : ∀ x ∈ L, ‖x‖ ≤ (n : ℝ) * s → x ∈ S)
    (hm : (m : ℝ) ≤ logRatio L s) : m ≤ rank (slice L S) := by
  have h := hm.trans_lt (logRatio_lt_rank_slice_succ L S hr hn hs hball)
  exact Nat.le_of_lt_succ (by exact_mod_cast h)

/-- The full `16*d` saving, with no loss from rounding at a power of two. -/
theorem rank_saving (hk : finrank ℝ S = k) (hr : rank L ≤ n) (hn : 4 ≤ n)
    (hs : 0 < s) (hball : ∀ x ∈ L, ‖x‖ ≤ (n : ℝ) * s → x ∈ S)
    (h : 16 * (d : ℝ) ≤ logRatio L s) : 16 * d ≤ k := by
  rw [← hk]
  refine (le_rank_slice L S hr hn hs hball ?_).trans (rank_slice_le L S)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

end CVPRelease.ShortRank
