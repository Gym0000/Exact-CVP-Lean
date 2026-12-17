import ExactCVP.ReleaseSeries
import GDD.External.Pi.Machin
import Mathlib
import ExactCVP.ReleaseAtanPi
import ExactCVP.ReleaseAtanRegisters

/-!
# The integer arctangent loops and the Machin approximation

* `atan_spec` describes the exact unreduced state at every term.
* `atan_register_bits` gives the signed width of its five fields for
  `1 ≤ c ≤ 239`. The projections of `AtanFits` use the field names of
  `Series.Atan`. The theorem `atan_field_bits` gives the equivalent bound on
  `z.natAbs.size + 1` for any entry in the list of fields.
* `piRatio_spec` describes the returned fraction at any precision.
* `piRatio_all_bits` covers both loops and the final integer arithmetic.
-/

namespace CVPRelease.AtanProof

open Series GDD.External.Pi

/-- Exact interpretation of a state after `k` terms. -/
structure AtanSpec (c : ℤ) (k : ℕ) (a : Atan) : Prop where
  den_pos : 0 < a.den
  value : (a.num : ℚ) / a.den = arctanPartialSum (1 / (c : ℚ)) k
  power : a.power = c ^ (2 * k + 1)
  odd : a.odd = ((2 * k + 1 : ℕ) : ℤ)
  sign : a.sign = (-1 : ℤ) ^ k
  den : a.den = ∏ i ∈ Finset.range k, ((2 * i + 1 : ℕ) : ℤ) * c ^ (2 * i + 1)

/-- Positivity of the base suffices for the exact identities. -/
theorem atan_spec {c : ℤ} (hc : 0 < c) (k : ℕ) : AtanSpec c k (atan c k) :=
  ⟨atan_den_pos hc k, atan_value hc k, atan_power c k, atan_odd c k,
    atan_sign c k, atan_den c k⟩

/-- Exact value, accuracy and signed output widths of a Machin fraction. -/
structure PiRatioSpec (j : ℕ) (P Q : ℤ) : Prop where
  num_pos : 0 < P
  den_pos : 0 < Q
  value : (P : ℚ) / Q = lo j
  bounds : 0 ≤ (P : ℝ) / Q ∧ (P : ℝ) / Q ≤ Real.pi
  error : |(P : ℝ) / Q - Real.pi| ≤ (1 / 2 : ℝ) ^ j
  num_bits : signedBits P ≤ registerBudget j
  den_bits : signedBits Q ≤ registerBudget j

/-- The actual integer pair has the required accuracy even at `j = 0`. -/
theorem piRatio_spec (j : ℕ) :
    PiRatioSpec j (piRatio j).1 (piRatio j).2 := by
  obtain ⟨hp, hu⟩ := piRatio_bounds j
  obtain ⟨hn, hd⟩ := piRatio_bits j
  exact ⟨piRatio_num_pos j, piRatio_den_pos j, piRatio_value j, ⟨hp.le, hu⟩,
    piRatio_error j, hn, hd⟩

/-- Uniform signed bounds on both loops, including the terminal states,
all loop counts up to the larger stopping index, and the final products. -/
theorem piRatio_all_bits (j : ℕ) :
    let k := 2 * (j + 1)
    let w := 4096 * (j + 2) ^ 2
    (∀ i ≤ k, StepFits 5 (atan 5 i) w) ∧
    (∀ i ≤ k + 1, StepFits 239 (atan 239 i) w) ∧
    (∀ i ≤ k + 1, signedBits (i : ℤ) ≤ w) ∧
    ProductsFit (atan 5 k) (atan 239 (k + 1)) w := by
  exact ⟨fun _ hi => atan_step_bits (j := j) (by decide) (by decide) (Nat.le_succ_of_le hi),
    fun _ hi => atan_step_bits (j := j) (by decide) (by decide) hi,
    fun _ hi => loop_counter_bits (j := j) hi, piRatio_products j⟩

end CVPRelease.AtanProof
