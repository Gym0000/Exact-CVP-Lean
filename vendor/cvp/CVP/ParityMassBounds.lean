module

public import CVP.ParityMass
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bounds on parity classes

Pairing a lattice point with its negative yields centered summability
from a single shifted sum. The class bound uses the supremum over all
translates by lattice points. A finite quotient is needed only when
adding up the class bounds.
-/

@[expose] public section
noncomputable section
namespace CVP.ParityMass

open CVP.RankGap
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] {K : AddSubgroup E} {x : E} {D s : ℝ}

/-- This states convergence for exactly the translate on which the
squared-distance offset is measured. -/
def Converges (K : AddSubgroup E) (x : E) (D s : ℝ) : Prop :=
  Summable fun k : K => energy D s (x + k)

theorem Converges.translate (h : Converges K x D s) (i : K) :
    Converges K (x+i) D s ∧ relative K (x+i) D s = relative K x D s := by
  let f := fun k : K => energy D s (x + k)
  have eq : (fun k : K => energy D s (x + i + k)) = f ∘ Equiv.addLeft i := by
    funext k
    simp [f, add_assoc]
  unfold Converges relative
  rw [eq]
  exact ⟨(Equiv.addLeft i).summable_iff.mpr h, (Equiv.addLeft i).tsum_eq f⟩

theorem Converges.narrow (h : Converges K x D (Real.sqrt 2 * s))
    (hD : ∀ i : K, D ≤ ‖x + i‖^2) : Converges K x D s :=
  Summable.of_nonneg_of_le (fun _ => (energy_pos ..).le)
    (fun i => energy_le_wide (hD i) _) h

variable [InnerProductSpace ℝ E]

/-- Summing over opposite points cancels the linear term. -/
theorem opposite_pair (D s : ℝ) (x y : E) :
    2 * energy D s x * weight s y ≤ energy D s (x+y) + energy D s (x-y) := by
  have h : (energy D s x * weight s y)^2 =
      energy D s (x+y) * energy D s (x-y) := by
    rw [split_energy D s (x+y), split_energy D s (x-y), ← mul_pow, parallelogram,
      mul_comm (weight s y)]
  apply le_of_sq_le_sq _ (add_nonneg (energy_pos ..).le (energy_pos ..).le)
  nlinarith only [h, sq_nonneg (energy D s (x+y) - energy D s (x-y))]

/-- No separate convergence assumption on the centered Gaussian is needed. -/
theorem centered_from_shift (h : Converges K x D s) :
    FiniteMass (K : Set E) s ∧ energy D s x * mass (K : Set E) s ≤ relative K x D s := by
  let f := fun k : K => energy D s (x + k)
  let g := fun k : K => weight s (k : E)
  have hf : Summable f := h
  have hr := (Equiv.neg K).summable_iff.mpr hf
  have pt (k : K) : 2 * energy D s x * g k ≤ f k + (f ∘ Equiv.neg K) k := by
    simpa only [g, f, Function.comp_apply, Equiv.neg_apply, AddSubgroup.coe_neg, sub_eq_add_neg]
      using opposite_pair D s x (k : E)
  have hp := mul_pos (by norm_num : (0:ℝ) < 2) (energy_pos D s x)
  have sm := Summable.of_nonneg_of_le (fun _ => mul_nonneg hp.le (weight_pos ..).le)
    pt (hf.add hr)
  have le := sm.tsum_le_tsum pt (hf.add hr)
  have eq : ∑' k, (f ∘ Equiv.neg K) k = ∑' k, f k := (Equiv.neg K).tsum_eq f
  rw [tsum_mul_left, hf.tsum_add hr, eq] at le
  refine ⟨(summable_mul_left_iff hp.ne').mp sm, ?_⟩
  change energy D s x * (∑' k, g k) ≤ ∑' k, f k
  linarith only [le]

/-- A closest point contributes at least the full centered mass after
normalization, even if it is not the zero representative. -/
theorem relative_lower (h : Converges K x D s) (hmin : ∃ i : K, ‖x+i‖^2 = D) :
    mass (K : Set E) s ≤ relative K x D s := by
  obtain ⟨i, hi⟩ := hmin
  obtain ⟨sm, eq⟩ := h.translate i
  have le := (centered_from_shift sm).2
  rw [eq, show energy D s (x+i) = 1 by simp [energy, hi], one_mul] at le
  exact le

/-- Narrowing by a factor of √2 decreases every bucket. -/
theorem bucket_narrow (h : Converges K x D (Real.sqrt 2 * s))
    (hD : ∀ i : K, D ≤ ‖x+i‖^2) (i : K) :
    bucket K (x+i) D s ≤ bucket K (x+i) D (Real.sqrt 2 * s) := by
  refine (bucket_summable (h.narrow hD) i).tsum_le_tsum ?_ (bucket_summable h i)
  intro k
  apply energy_le_wide
  simpa only [two_smul, AddSubgroup.coe_add, add_assoc] using hD (i + (k+k))

/-- Every parity class at the wide scale is bounded by the centered
mass at the narrow scale. The surrounding translate can be arbitrary. -/
theorem bucket_le_mass (h : Converges K x D (Real.sqrt 2 * s))
    (hD : ∀ i : K, D ≤ ‖x+i‖^2) (i : K) :
    bucket K (x+i) D (Real.sqrt 2 * s) ≤ mass (K : Set E) s := by
  let F := fun j : K => bucket K (x+j) D (Real.sqrt 2 * s)
  have hn (j : K) : 0 ≤ F j := tsum_nonneg fun _ => (energy_pos ..).le
  have hb : BddAbove (Set.range F) := by
    refine ⟨relative K x D (Real.sqrt 2 * s), ?_⟩
    rintro _ ⟨j, rfl⟩
    exact bucket_le_total h j
  have hs : Summable fun k : K => weight s (k : E) := (centered_from_shift (h.narrow hD)).1
  refine bounded_of_square (F := F) hn hb (show 0 ≤ mass (K : Set E) s from
    tsum_nonneg fun _ => (weight_pos ..).le) ?_ i
  intro j
  dsimp only [F]
  rw [bucket_square (bucket_summable h j)]
  have major (f : K) : weight s (f:E) * bucket K (x+j-f) D s ≤
      weight s (f:E) * (⨆ u, F u) := by
    rw [show x + (j:E) - f = x + ((j-f : K) : E) by rw [AddSubgroup.coe_sub]; abel]
    exact mul_le_mul_of_nonneg_left ((bucket_narrow h hD (j-f)).trans (le_ciSup hb _))
      (weight_pos ..).le
  have sm := Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (weight_pos ..).le (tsum_nonneg fun _ => (energy_pos ..).le))
    major (hs.mul_right _)
  have le := sm.tsum_le_tsum major (hs.mul_right _)
  rw [tsum_mul_right] at le
  exact le

/-- A pointwise lower bound on the squared excess in one class produces
an exponential penalty for that class at the narrow scale. -/
theorem bucket_tail (h : Converges K x D (Real.sqrt 2 * s))
    (hD : ∀ i : K, D ≤ ‖x+i‖^2) (i : K) (δ : ℝ)
    (hgap : ∀ k : K, δ ≤ ‖x+i+(2:ℝ) • (k:E)‖^2 - D) :
    bucket K (x+i) D s ≤ Real.exp (-Real.pi * δ / (2*s^2)) * mass (K : Set E) s := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bucket_le_mass h hD i)
    (Real.exp_pos (-Real.pi * δ / (2*s^2))).le)
  unfold bucket
  rw [← tsum_mul_left]
  refine (bucket_summable (h.narrow hD) i).tsum_le_tsum ?_
    ((bucket_summable h i).mul_left _)
  intro k
  rw [split_energy D s, sq]
  apply mul_le_mul_of_nonneg_right _ (energy_pos ..).le
  rw [energy, mul_pow, Real.sq_sqrt (by norm_num)]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left (hgap k) (neg_nonpos.mpr Real.pi_pos.le)) (by positivity))

end CVP.ParityMass
