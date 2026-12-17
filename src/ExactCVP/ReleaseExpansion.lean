import ExactCVP.ReleaseSeries
import Mathlib
import ExactCVP.ReleaseExpansionInvariant
import ExactCVP.ReleaseExpansionRound
import ExactCVP.ReleaseExpansionBits

/-!
# Finite exponential sums and dyadic rounding

`partialSum_invariant` describes the actual unreduced registers.
`Invariant.step` and `partialSum_iterate` allow one update or a block of updates.
`expansion_spec` packages the exact states, the temporary widths and the
rounded reciprocal. For the term count in `Series.coin`, `terms_spec` gives
one quadratic bound for both the expansion and the rounding arithmetic.
-/

namespace CVPRelease.Expansion

open Series

variable {u v : ℤ} {w k i h b : ℕ} {a a' : ExpSum}

/-- Two states meeting the invariant at the same iteration agree in every
register. Equality of the exact denominators is essential here. -/
theorem Invariant.unique (s : Invariant u v i a) (s' : Invariant u v i a') : a = a' := by
  have hd := s.den.trans s'.den.symm
  have he := s.value.trans s'.value.symm
  rw [← hd] at he
  have hd' : (a.den : ℝ) ≠ 0 := by exact_mod_cast s.den_pos.ne'
  have hn : a.num = a'.num := by exact_mod_cast (div_left_inj₀ hd').mp he
  have hp := s.power.trans s'.power.symm
  have hi := s.index.trans s'.index.symm
  cases a
  cases a'
  exact ExpSum.mk.injEq .. |>.mpr ⟨hn, hd, hp, hi⟩

/-- Identify a register tuple using just its invariant, without a trace. -/
theorem Invariant.eq_partialSum (s : Invariant u v i a) (hu : 0 ≤ u) (hv : 0 < v) :
    a = partialSum u v i :=
  s.unique (partialSum_invariant hu hv i)

/-- Resuming the program for `n` updates after any prefix gives exactly
the same integer tuple as running the whole loop. -/
theorem partialSum_iterate (u v : ℤ) (i n : ℕ) :
    (ExpSum.step u v)^[n] (partialSum u v i) = partialSum u v (i + n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, ← Nat.add_assoc, partialSum]

/-- A loop reading arbitrary registers can use the uniform bounds as soon
as it has established the invariant at its current index. -/
theorem Invariant.fits (s : Invariant u v i a) (hu : 0 ≤ u) (hv : 0 < v)
    (sizes : LoopFits b u v k) (hi : i ≤ k) :
    StateFits b a ∧ StepFits b u v a := by
  rw [s.eq_partialSum hu hv]
  exact ⟨sizes.state i hi, sizes.step i hi⟩

/-- The stored reciprocal is exactly the inverse of the finite sum. -/
theorem Invariant.reciprocal (s : Invariant u v k a) :
    (a.den : ℝ) / a.num =
      (∑ i ∈ Finset.range (k + 1), ((u : ℝ) / v) ^ i / i.factorial)⁻¹ := by
  rw [← s.value, inv_div]

/-- The dyadic result approximates the reciprocal of the finite sum. -/
theorem Invariant.round_error (s : Invariant u v k a) (h : ℕ) :
    |(Series.round h a : ℝ) / 2 ^ h -
      (∑ i ∈ Finset.range (k + 1), ((u : ℝ) / v) ^ i / i.factorial)⁻¹| ≤
        (1 / 2 : ℝ) ^ (h + 1) := by
  rw [← s.reciprocal]
  exact Expansion.round_error h s.den_pos s.den_le_num

/-- A shared width for the series loop and final rounding at independent
precision `h`. Only the rounding part depends on the precision. -/
def width (w k h : ℕ) : ℕ :=
  max (loopWidth w k) (stateWidth w k k + h + 2)

/-- The quadratic bound absorbs the rounding cost for `h ≤ k`. Larger
precisions require at most one more bit per additional precision bit. -/
theorem width_le (w k h : ℕ) :
    width w k h ≤ (w + k + 2) ^ 2 + (h - k) := by
  refine max_le ((loopWidth_le w k).trans (Nat.le_add_right _ _)) ?_
  have hm := Nat.mul_le_mul_left k (stepGrowth_le w k)
  have hc : stateWidth w k k + k + 2 ≤ (w + k + 2) ^ 2 := by
    unfold stateWidth
    nlinarith
  omega

/-- Interface for a loop of `k` updates followed by rounding to `h`
fractional bits, all at a common magnitude width `b`. -/
structure ExpansionSpec (b : ℕ) (u v : ℤ) (k h : ℕ) : Prop extends LoopFits b u v k where
  invariant : ∀ i ≤ k, Invariant u v i (partialSum u v i)
  rounding : RoundFits b h (partialSum u v k)
  bounds : 0 ≤ Series.round h (partialSum u v k) ∧ Series.round h (partialSum u v k) ≤ 2 ^ h
  error : |(Series.round h (partialSum u v k) : ℝ) / 2 ^ h -
    (∑ i ∈ Finset.range (k + 1), ((u : ℝ) / v) ^ i / i.factorial)⁻¹| ≤
      (1 / 2 : ℝ) ^ (h + 1)

/-- All obligations at any width covering the explicit common bound. -/
theorem expansion_spec_of_le (hu : 0 ≤ u) (hv : 0 < v)
    (huw : u.natAbs.size ≤ w) (hvw : v.natAbs.size ≤ w) (hb : width w k h ≤ b) :
    ExpansionSpec b u v k h := by
  have s := partialSum_invariant hu hv k
  have hw := (partialSum_fits huw hvw (le_refl k)).round h s.den_pos s.den_le_num
  obtain ⟨hl, hr⟩ := max_le_iff.mp hb
  exact ⟨(loop_fits huw hvw k).mono hl, fun i _ => partialSum_invariant hu hv i,
    hw.mono hr, round_bounds h s.den_pos s.den_le_num, s.round_error h⟩

/-- Complete expansion and rounding guarantee at arbitrary precision. -/
theorem expansion_spec (hu : 0 ≤ u) (hv : 0 < v)
    (huw : u.natAbs.size ≤ w) (hvw : v.natAbs.size ≤ w) (k h : ℕ) :
    ExpansionSpec ((w + k + 2) ^ 2 + (h - k)) u v k h :=
  expansion_spec_of_le hu hv huw hvw (width_le w k h)

/-- When precision is bounded by the iteration count the same polynomial
covers all registers of both stages. -/
theorem expansion_spec_of_precision_le (hu : 0 ≤ u) (hv : 0 < v)
    (huw : u.natAbs.size ≤ w) (hvw : v.natAbs.size ≤ w) (hh : h ≤ k) :
    ExpansionSpec ((w + k + 2) ^ 2) u v k h := by
  simpa only [Nat.sub_eq_zero_of_le hh, Nat.add_zero] using expansion_spec hu hv huw hvw k h

/-- The release term schedule always accommodates the requested precision. -/
theorem terms_spec (hu : 0 ≤ u) (hv : 0 < v)
    (huw : u.natAbs.size ≤ w) (hvw : v.natAbs.size ≤ w) (h : ℕ) :
    ExpansionSpec ((w + terms h + 2) ^ 2) u v (terms h) h := by
  exact expansion_spec_of_precision_le hu hv huw hvw (by unfold terms; omega)

end CVPRelease.Expansion
