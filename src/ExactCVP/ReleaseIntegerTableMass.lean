import ExactCVP.ReleaseIntegerTableLeaf

/-!
# Atoms of the actual two-stage law

The weight of a payload is the sum over its entire preimage. The timeout
atom is added before applying the adaptive reverse kernel.
-/

namespace CVPRelease.IntegerTable

open GDD.Prob GDD.Sampling Finset
open Suffix (Table total lookup actual fallbackProb)
open IntegerReverse (State)
open Scalar (Tape)

variable {N d w p : ℕ} {X : Type} [DecidableEq X]

/-- Includes fallback mass even for a payload with no positive entries. -/
theorem actual_atom (t : Table N) (ht : 0 < total t) (fallback : Fin N) (f : Fin N → X)
    (r : ℕ) (y : X) :
    (actual t fallback f r y).toReal =
      (1 - fallbackProb t r) * ((∑ i with f i = y, (lookup t i : ℝ)) / total t) +
      if f fallback = y then fallbackProb t r else 0 := by
  have hs : (total t : ℝ) = ∑ i, (lookup t i : ℝ) := by rw [Suffix.total_eq_sum, Nat.cast_sum]
  rw [← eventProb_singleton, Suffix.actual_mixture t fallback f r ht,
    Weights.law_eq_sum, ← hs]
  have he : fallbackProb t r * Weights.hit {y} (f fallback) =
      if f fallback = y then fallbackProb t r else 0 := by
    by_cases h : f fallback = y <;> simp [Weights.hit, h]
  rw [he]
  rfl

/-- A completely cut-off payload can be observed exactly via the fallback. -/
theorem fallback_only (t : Table N) (ht : 0 < total t) (fallback : Fin N) (f : Fin N → X)
    (r : ℕ) (hz : ∀ i, f i = f fallback → lookup t i = 0) :
    (actual t fallback f r (f fallback)).toReal = Weights.reject (total t) ^ r := by
  have he : (∑ i with f i = f fallback, (lookup t i : ℝ)) = 0 :=
    sum_eq_zero fun i hi => by rw [hz i (mem_filter.mp hi).2, Nat.cast_zero]
  rw [actual_atom _ ht, he, zero_div, mul_zero, zero_add, ite_eq_left rfl,
    Suffix.fallbackProb_eq _ _ ht]

/-- Exact atom including all histories of the actual reverse sampler. -/
theorem program_mass (t : Table N) (ht : 0 < total t) (fallback : Fin N) (f : Fin N → X)
    {width : Fin d → ℚ} (positive : ∀ i, 0 < width i)
    (sizes : ∀ i, ScalarBounds.ratBits (width i) ≤ w) (hp : 1 ≤ p)
    (centers : X → Fin d → State d → ℚ) (y : X) (z : State d) :
    let ρ := Weights.reject (total t) ^ (p+2)
    (((Draw.uniform (Tape (bits t d w p))).map
      (program t fallback f w p width centers id)) (y, z)).toReal =
      ((1 - ρ) * ((∑ j with f j = y, (lookup t j : ℝ)) / total t) +
        (if f fallback = y then ρ else 0)) *
      (∏ i, IntegerReverse.kernel p width (centers y) i (IntegerReverse.before i z) (z i)).toReal := by
  rw [law, LeafTV.leaf_eq_map, PMF.map_id, LeafTV.joint_mass, actual_atom _ ht,
    Suffix.fallbackProb_eq _ _ ht, reverse_law positive sizes hp, Reverse.reversePMF_mass]

#print axioms actual_atom
#print axioms fallback_only
#print axioms program_mass

end CVPRelease.IntegerTable
