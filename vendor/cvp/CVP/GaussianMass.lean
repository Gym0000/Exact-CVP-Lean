module

public import CVP.ParityMass
public import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of shifted Gaussian sums on discrete subgroups

All dimensions below are intrinsic to the lattice unless explicitly
indicated. The ambient Euclidean space need not be spanned by the group.
The convergence proof uses Mathlib's summability of shifted inverse powers.
-/

@[expose] public section
noncomputable section
namespace CVP.GaussianMass

open RankGap ParityMass
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s t : ℝ} (K : AddSubgroup E)

omit [InnerProductSpace ℝ E] in
theorem shift_zero (s : ℝ) : shifted K s 0 = mass (K : Set E) s := by
  simp [shifted, mass]

omit [InnerProductSpace ℝ E] in
theorem periodic (s : ℝ) (x : E) {v : E} (hv : v ∈ K) :
    shifted K s (x+v) = shifted K s x := by
  simpa only [shifted, Equiv.coe_addLeft, AddSubgroup.coe_add, add_assoc] using
    (Equiv.addLeft (⟨v, hv⟩ : K)).tsum_eq (fun z : K => weight s (x+z))

omit [InnerProductSpace ℝ E] in
theorem shift_nonneg (s : ℝ) (x : E) : 0 ≤ shifted K s x :=
  tsum_nonneg fun _ => (weight_pos ..).le

omit [InnerProductSpace ℝ E] in
private theorem decay (a : ℝ) (ha : 0 < a) (d : ℕ) {x : E} (hx : x ≠ 0) :
    Real.exp (-(a * ‖x‖^2)) ≤ ((d.factorial:ℝ) / a^d) * ‖x‖⁻¹^(2*d) := by
  have nx := norm_pos_iff.mpr hx
  have fac : (0:ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  have h := Real.pow_div_factorial_le_exp (a * ‖x‖^2) (by positivity) d
  rw [Real.exp_neg]
  refine (inv_anti₀ (by positivity) h).trans_eq ?_
  rw [mul_pow, ← pow_mul, inv_div, inv_pow, div_mul_eq_div_div, div_eq_mul_inv]

variable [FiniteDimensional ℝ E] [DiscreteTopology K]

/-- An integral coordinate system also exists for a rank-zero or
non-spanning discrete subgroup. It is used for reindexing only. -/
def coords : K ≃+ (Fin (Module.finrank ℤ (AddSubgroup.toIntSubmodule K)) → ℤ) := by
  let L := AddSubgroup.toIntSubmodule K
  let _ : DiscreteTopology L := ‹DiscreteTopology K›
  exact (Module.finBasis ℤ L).equivFun.toAddEquiv

theorem countable : Countable K := (coords K).injective.countable

theorem summable (hs : 0 < s) (x : E) :
    Summable (fun k : K => weight s (x+k)) := by
  let L := AddSubgroup.toIntSubmodule K
  let _ : DiscreteTopology L := ‹DiscreteTopology K›
  let d := Module.finrank ℤ L + 1
  let a := Real.pi / s^2
  have ha : 0 < a := by unfold a; positivity
  have major : Summable (fun k : K => ‖(k:E) - (-x)‖⁻¹^(2*d)) :=
    ZLattice.summable_norm_sub_inv_pow L _ (by unfold d; omega) _
  have outside : ∀ᶠ k : K in Filter.cofinite, x+(k:E) ≠ 0 := by
    rw [Filter.eventually_cofinite]
    apply Set.Subsingleton.finite
    intro i hi j hj
    exact Subtype.ext (add_left_cancel ((not_not.mp hi).trans (not_not.mp hj).symm))
  apply (major.mul_left ((d.factorial:ℝ)/a^d)).of_norm_bounded_eventually
  filter_upwards [outside] with k hk
  rw [Real.norm_of_nonneg (weight_pos ..).le, sub_neg_eq_add, add_comm (k:E)]
  have eq : weight s (x+k) = Real.exp (-(a * ‖x+(k:E)‖^2)) := by
    unfold weight a
    congr 1
    ring
  rw [eq]
  exact decay _ ha d hk

theorem finite_mass (hs : 0 < s) : FiniteMass (K : Set E) s := by
  unfold FiniteMass
  exact (summable K hs 0).congr (fun k => by rw [zero_add])

theorem shift_pos (hs : 0 < s) (x : E) : 0 < shifted K s x :=
  (summable K hs x).tsum_pos (fun _ => (weight_pos ..).le) 0 (weight_pos ..)

/-- A nearest point to the negative shift provides one minimum for
the entire translate. No choice of coordinates or fundamental cell is needed. -/
theorem nearest (x : E) : ∃ k : K, ∀ j : K, ‖x+k‖ ≤ ‖x+j‖ := by
  have closed : IsClosed (K : Set E) := AddSubgroup.isClosed_of_discreteTopology
  obtain ⟨v, hv, h⟩ := closed.exists_infDist_eq_dist ⟨0, K.zero_mem⟩ (-x)
  refine ⟨⟨v,hv⟩, fun j => ?_⟩
  have hj : dist (-x) v ≤ dist (-x) j := h.symm.trans_le
    (Metric.infDist_le_dist_of_mem (show (j:E) ∈ (K : Set E) from j.property))
  simpa only [dist_eq_norm, ← neg_add', norm_neg] using hj

/-- Uniform boundedness precedes the proof of maximality at zero.
Translation by a minimizing vector keeps the series unchanged. -/
theorem coarse (hs : 0 < s) (x : E) :
    shifted K s x ≤ mass (K : Set E) (2*s) := by
  obtain ⟨v, hv⟩ := nearest K x
  rw [← periodic K s x v.property]
  apply (summable K hs (x+v)).tsum_le_tsum _ (finite_mass K (by positivity : 0 < 2*s))
  intro k
  have hmin : ‖x+v‖ ≤ ‖x+v+(k:E)‖ := by
    simpa only [AddSubgroup.coe_add, add_assoc] using hv (v+k)
  have triangle : ‖(k:E)‖ ≤ 2 * ‖x+v+(k:E)‖ := by
    have h := norm_sub_le (x+v+(k:E)) (x+v)
    rw [add_sub_cancel_left] at h
    linarith only [h, hmin]
  rw [weight, weight, Real.exp_le_exp, mul_pow]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) triangle 2)
    Real.pi_pos.le
  rw [mul_pow] at h
  rw [neg_mul, neg_mul, neg_div, neg_div, neg_le_neg_iff,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg s)]

end CVP.GaussianMass
