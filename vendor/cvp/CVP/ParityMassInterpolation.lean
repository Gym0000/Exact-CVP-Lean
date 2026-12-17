module

public import CVP.ParityMassDigits
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summed square identity and centered Gaussian interpolation -/

@[expose] public section
noncomputable section
namespace CVP.ParityMass

open CVP.RankGap

variable {E : Type*} [NormedAddCommGroup E] {K : AddSubgroup E} {x : E} {D s : ℝ}
    {ι : Type*} [Fintype ι] {rep : ι → K}

@[simp] theorem relative_zero (K : AddSubgroup E) (s : ℝ) :
    relative K 0 0 s = mass (K : Set E) s := by
  simp only [relative, zero_add, energy_zero, mass]
  rfl

theorem centered_converges (h : FiniteMass (K : Set E) s) : Converges K 0 0 s := by
  simp only [Converges, zero_add, energy_zero]
  exact h

variable [InnerProductSpace ℝ E]

/-- Summing over all parity classes removes the translate by the
half-difference. This identity does not require centered maximality. -/
theorem sum_squares (hr : Representatives 2 rep)
    (h : Converges K x D (Real.sqrt 2 * s)) (hD : ∀ i : K, D ≤ ‖x+i‖^2) :
    ∑ i, bucket K (x + rep i) D (Real.sqrt 2 * s) ^ 2 =
      mass (K : Set E) s * relative K x D s := by
  let g := fun i (f : K) => weight s (f : E) * bucket K (x + rep i - f) D s
  have small := h.narrow hD
  have hw : Summable fun k : K => weight s (k:E) := (centered_from_shift small).1
  have shift (f : K) : ∑ i, bucket K (x + rep i - f) D s = relative K x D s := by
    obtain ⟨sm, eq⟩ := small.translate (-f)
    rw [parity_partition hr sm] at eq
    refine Eq.trans ?_ eq
    refine Finset.sum_congr rfl fun i _ => congrArg (fun z => bucket K z D s) ?_
    rw [AddSubgroup.coe_neg]
    abel
  have summable (i : ι) (_ : i ∈ Finset.univ) : Summable (g i) := by
    refine Summable.of_nonneg_of_le (fun _ =>
      mul_nonneg (weight_pos ..).le (tsum_nonneg fun _ => (energy_pos ..).le)) ?_
        (hw.mul_right (relative K x D s))
    intro f
    unfold g
    apply mul_le_mul_of_nonneg_left _ (weight_pos ..).le
    rw [show x + (rep i:E) - f = x + ((rep i - f : K) : E) by rw [AddSubgroup.coe_sub]; abel]
    exact bucket_le_total small _
  calc
    _ = ∑ i, ∑' f, g i f := Finset.sum_congr rfl fun i _ =>
      bucket_square (bucket_summable h (rep i))
    _ = ∑' f, ∑ i, g i f := (Summable.tsum_finsetSum summable).symm
    _ = ∑' f : K, weight s (f:E) * relative K x D s := by
      refine tsum_congr fun f => ?_
      simp only [g, ← Finset.mul_sum, shift]
    _ = _ := by rw [tsum_mul_right]; rfl

/-- The exact centered formula, obtained before any inequality is used. -/
theorem centered_square (hr : Representatives 2 rep) (h : FiniteMass (K : Set E) s) :
    mass (K : Set E) (s / Real.sqrt 2) ^ 2 = ∑ i, bucket K (rep i) 0 s ^ 2 := by
  have hw : Real.sqrt 2 * (s / Real.sqrt 2) = s := mul_div_cancel₀ _ (by positivity)
  have sm : Converges K 0 0 (Real.sqrt 2 * (s / Real.sqrt 2)) := by
    rw [hw]
    exact centered_converges h
  have eq := sum_squares hr sm (fun _ => sq_nonneg _)
  simpa only [hw, zero_add, relative_zero, sq] using eq.symm

/-- Scaling the parity class by 1/2 gives an ordinary shifted Gaussian
sum at half the width. -/
theorem bucket_eq_shifted (K : AddSubgroup E) (x : E) (s : ℝ) :
    bucket K x 0 s = shifted K (s/2) ((1/2 : ℝ) • x) := by
  refine tsum_congr fun k => ?_
  have eq : x + (2 : ℝ) • (k : E) =
      (2 : ℝ) • ((1/2 : ℝ) • x + (k:E)) := by
    rw [smul_add, smul_smul, show (2:ℝ)*(1/2) = 1 by norm_num, one_smul]
  rw [energy_zero, eq, weight, weight, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  congr 1
  ring

/-- The only extra analytic input used in the upper bound is the
centered maximum at half the width. -/
theorem interpolation (hr : Representatives 2 rep) (h : FiniteMass (K : Set E) s)
    (center : ∀ y, shifted K (s/2) y ≤ mass (K : Set E) (s/2)) :
    mass (K : Set E) (s / Real.sqrt 2) ^ 2 ≤
      mass (K : Set E) s * mass (K : Set E) (s/2) := by
  have eq := parity_partition hr (centered_converges h)
  simp only [relative_zero, zero_add] at eq
  rw [centered_square hr h, eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left ((bucket_eq_shifted ..).trans_le (center _))
    (tsum_nonneg fun _ => (energy_pos ..).le)

end CVP.ParityMass
