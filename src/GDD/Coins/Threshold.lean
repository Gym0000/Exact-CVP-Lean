module

public import GDD.Coins.Finite
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.MeasureTheory.Measure.Real

/-! Strict threshold comparison and exact finite Bernoulli moments. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

public section

noncomputable section

namespace GDD.Coins

/-- One grid step at precision `p`. -/
@[expose] def dyadicStep (p : ℕ) : ℝ := ((2 : ℝ) ^ p)⁻¹

theorem dyadicStep_pos (p : ℕ) : 0 < dyadicStep p := by
  unfold dyadicStep
  positivity

theorem tendsto_dyadicStep : Tendsto dyadicStep atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0)
  simpa only [inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num))

/-- The real grid point represented by the integer prefix. -/
@[expose] def dyadicValue {p : ℕ} (j : Fin (2 ^ p)) : ℝ := (j.val : ℝ) * dyadicStep p

/-- The integer cutoff for a threshold `q`. -/
def cutoff (p : ℕ) (q : ℝ) : ℕ := ⌈q * (2 : ℝ) ^ p⌉₊

theorem cutoff_le {p : ℕ} {q : ℝ} (hq : q ≤ 1) : cutoff p q ≤ 2 ^ p := by
  rw [cutoff, Nat.ceil_le, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_of_le_one_left (by positivity) hq

theorem dyadicValue_lt_iff {p : ℕ} (j : Fin (2 ^ p)) (q : ℝ) :
    dyadicValue j < q ↔ j.val < cutoff p q := by
  rw [cutoff, Nat.lt_ceil, dyadicValue, dyadicStep, ← div_eq_mul_inv,
    div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ p)]

/-- The real success probability from rounding the cutoff upward. -/
theorem cutoff_mass_bounds (p : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    q ≤ (cutoff p q : ℝ) * dyadicStep p ∧ (cutoff p q : ℝ) * dyadicStep p < q + dyadicStep p := by
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  constructor
  · rw [dyadicStep, ← div_eq_mul_inv, le_div_iff₀ hp]
    exact Nat.le_ceil _
  · rw [dyadicStep, ← div_eq_mul_inv, div_lt_iff₀ hp, add_mul,
      inv_mul_cancel₀ hp.ne']
    exact Nat.ceil_lt_add_one (mul_nonneg hq hp.le)

/-- The real value of a Bernoulli indicator. -/
def thresholdIndicator (u q : ℝ) : ℝ := if u < q then 1 else 0

theorem thresholdIndicator_eq (u q : ℝ) : thresholdIndicator u q = if u < q then 1 else 0 := by
  rw [thresholdIndicator]

theorem thresholdIndicator_mem_Icc (u q : ℝ) : thresholdIndicator u q ∈ Icc (0 : ℝ) 1 := by
  by_cases h : u < q <;> simp [thresholdIndicator, h]

@[fun_prop] theorem measurable_thresholdIndicator {Ω : Type*} [MeasurableSpace Ω]
    {u q : Ω → ℝ} (hu : Measurable u) (hq : Measurable q) :
    Measurable (fun ω => thresholdIndicator (u ω) (q ω)) := by
  exact Measurable.ite (measurableSet_lt hu hq) measurable_const measurable_const

theorem integral_thresholdIndicator {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {u q : Ω → ℝ} (hu : Measurable u) (hq : Measurable q) :
    (∫ ω, thresholdIndicator (u ω) (q ω) ∂μ) = μ.real {ω | u ω < q ω} :=
  integral_indicator_one (measurableSet_lt hu hq)

/-- The real indicator of the finite comparison. -/
def machineCoin {p K : ℕ} (e : Fin K → ZMod 2) (q : ℝ) (s : MachineSeed p K) : ℝ :=
  thresholdIndicator (dyadicValue (machineJ e s)) q

theorem machineCoin_eq_thresholdIndicator {p K : ℕ} (e : Fin K → ZMod 2) (q : ℝ)
    (s : MachineSeed p K) :
    machineCoin e q s = thresholdIndicator (dyadicValue (machineJ e s)) q := by
  rw [machineCoin]

theorem machineCoin_eq {p K : ℕ} (e : Fin K → ZMod 2) (q : ℝ) (s : MachineSeed p K) :
    machineCoin e q s = if machineAccept e (cutoff p q) s then 1 else 0 := by
  simp [machineCoin, thresholdIndicator, dyadicValue_lt_iff, machineAccept]

@[fun_prop] theorem measurable_machineCoin {p K : ℕ} (e : Fin K → ZMod 2) (q : ℝ) :
    Measurable (machineCoin (p := p) e q) := measurable_of_finite _

private theorem uniformFin_real_lt {N m : ℕ} (hm : m ≤ N) :
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin N))).real {j | j.val < m} =
      (m : ℝ) / N := by
  let e : Fin m ≃ {j : Fin N // j.val < m} :=
    { toFun := fun j => ⟨⟨j.val, j.isLt.trans_le hm⟩, j.isLt⟩
      invFun := fun j => ⟨j.val.val, j.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_subtype] at hcard
  simp only [Measure.real, Measure.uniformOfFinset_apply, mem_ofPred_eq, ← hcard,
    Finset.card_univ, Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast]

/-- The probability of an integer test with a cutoff in the `p`-bit range, including its upper end. -/
theorem measureReal_machineJ_lt {p K m : ℕ} (e : Fin K → ZMod 2) (hm : m ≤ 2 ^ p) :
    (machineSeedLaw p K).real {s | (machineJ e s).val < m} = (m : ℝ) * dyadicStep p := by
  have h := uniformFin_real_lt hm
  rw [← map_machineJ (K := K) e] at h
  change (machineSeedLaw p K).real ((machineJ e) ⁻¹' {j | j.val < m}) = _
  rw [← map_measureReal_apply (measurable_machineJ e) ((Set.toFinite _).measurableSet)]
  simpa only [dyadicStep, div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat] using h

/-- The success probability of a grid comparison is the rounded threshold. -/
theorem measureReal_machineGrid_lt {p K : ℕ} (e : Fin K → ZMod 2) {q : ℝ} (hq : q ≤ 1) :
    (machineSeedLaw p K).real {s | dyadicValue (machineJ e s) < q} =
      (cutoff p q : ℝ) * dyadicStep p := by
  simpa only [dyadicValue_lt_iff] using measureReal_machineJ_lt e (cutoff_le hq (p := p))

/-- The first moment is exactly the cutoff divided by `2^p`. -/
theorem integral_machineCoin {p K : ℕ} (e : Fin K → ZMod 2) {q : ℝ} (hq : q ≤ 1) :
    (∫ s, machineCoin e q s ∂machineSeedLaw p K) = (cutoff p q : ℝ) * dyadicStep p := by
  unfold machineCoin
  rw [integral_thresholdIndicator _ (measurable_of_finite _) measurable_const,
    measureReal_machineGrid_lt e hq]

/-- Rounding incurs at most one grid step of bias. -/
theorem abs_integral_machineCoin_sub_le {p K : ℕ} (e : Fin K → ZMod 2) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) :
    |(∫ s, machineCoin e q s ∂machineSeedLaw p K) - q| ≤ dyadicStep p := by
  rw [integral_machineCoin e hq.2]
  obtain ⟨hl, hu⟩ := cutoff_mass_bounds p hq.1
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  exact sub_le_iff_le_add.mpr (by simpa [add_comm] using hu.le)

/-- The product moment factors at distinct keys, for any fixed thresholds. -/
theorem integral_machineCoin_mul {p K : ℕ} {e f : Fin K → ZMod 2} (h : e ≠ f) (q r : ℝ) :
    (∫ s, machineCoin e q s * machineCoin f r s ∂machineSeedLaw p K) =
      (∫ s, machineCoin e q s ∂machineSeedLaw p K) * ∫ s, machineCoin f r s ∂machineSeedLaw p K := by
  have hi : IndepFun (machineCoin (p := p) e q) (machineCoin f r) (machineSeedLaw p K) :=
    (indepFun_machineJ h).comp (measurable_of_finite (fun j => thresholdIndicator (dyadicValue j) q))
      (measurable_of_finite (fun j => thresholdIndicator (dyadicValue j) r))
  exact hi.integral_mul_eq_mul_integral (measurable_machineCoin e q).aestronglyMeasurable
    (measurable_machineCoin f r).aestronglyMeasurable

end GDD.Coins

public section

namespace GDD.Coins

/-- The cutoff is the upward integer rounding of the scaled threshold. -/
theorem cutoff_eq_natCeil (p : ℕ) (q : ℝ) : cutoff p q = ⌈q * (2 : ℝ) ^ p⌉₊ := by
  rw [cutoff]

end GDD.Coins
