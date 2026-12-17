import G2.ScalarRounded
import GDD.Alg.Exact.NumericGridMeter
import ExactCVP.ReleaseCoinAccuracy

/-!
# A costed arithmetic reference for the G2 scalar coin

`roundedRun` returns the exact integer. `cutoffRun` first tests h ≤ x.
`roundedDyadic` and `cutoffDyadic` also construct the denominator. All four
are executable on the canonical numerator and denominator of a rational.
The only use of real π and exp is in proofs and specifications.

The accounting is the supplied `Numeric.Eval` arithmetic model. It observes
maximum magnitude bits, peak live word count and arithmetic operations.
Width observers and the polynomial are analysis data. No width observer
feeds a comparison, iteration count or arithmetic result.

A physical implementation still needs signed word representation, loads,
stores, control and loop frames, cross products, addition, negation, doubling,
Euclidean quotient and remainder, normalization, and the two finite series.
This file makes no claim of a fixed machine text, placement, memory isolation
or instruction count. In particular, an arithmetic operation on long words
can require multiple machine instructions.
-/

namespace CVPRelease.Coin
open GDD.Alg.Exact.Numeric G2.CVPBridge
open scoped Real

/-- Full trace agreement with the supplied arithmetic, including unreduced
products and the cost of constructing the grid denominator. The walk consumes
the output of the doubling loop directly. -/
theorem roundedRun_numeric (h : ℕ) (x : ℚ) :
    roundedRun h x =
      let l := lengthRun x.num.natAbs
      let j := h+1+2+l.out
      let prec : Eval ℕ := ⟨j, max x.num.natAbs.size (max j.size (max 2 l.bits)),
        max 3 l.slots, l.ops+6⟩
      let weight := withWord prec fun t => mul (neg (rat x)) (machin false t)
      let e := keep weight fun s =>
        let p := twoPower (h+2)
        have pos : 0 < p.out := (twoPower_spec (h+2)).1.symm ▸ Nat.two_pow_pos _
        let u := gridWalk s (h+1) p.out pos (h+2)
        ⟨u.out, max 2 (max (h+1+2).size (max p.bits u.bits)),
          max 4 (max (3+p.slots) (4+u.slots)), p.ops+7+u.ops⟩
      let r := roundIndex e.out.1
      ⟨r.out, max e.bits r.bits, max e.slots (2+r.slots), e.ops+r.ops⟩ := by
  simp only [roundedRun, fine, keep, bisectRun_eq, score, withWord, productAt_eq,
    precision, Trace.bitLength_eq, Trace.bits_eq, (twoPower_spec _).1]

/-- Degree seven in n = w+h. Each of s and d is quadratic. The last
factor of n+3 accounts for the length of the fine-grid walk. -/
def polynomial (n : ℕ) : ℕ :=
  let s := 1000*((n+5)*(n+5)) + 4*n + 16
  let d := n+s+9
  s + (n+3) * (4*d*d*(40*s+207) + 192*s + 4*n + 1021) + 8*n + 43

/-- Eliminate every imported cost abbreviation from the public bound. -/
theorem price_eq_polynomial (n) : price n = polynomial n := by
  unfold price cutoffPrice roundPrice walkPrice polynomial
  change _ = scorePrice n + (n+3) *
    (4*(n+scorePrice n+9)*(n+scorePrice n+9)*(40*scorePrice n+207) +
      192*scorePrice n + 4*n + 1021) + 8*n + 43
  ring

/-- The integer, output fraction, analytical error and costs in one contract.
The public fraction is deliberately unreduced, even for zero or unit mass. -/
structure Certified (w h : ℕ) (x : ℚ) (target : ℕ) (m : Eval ℕ) (q : Eval Frac) : Prop where
  exact_integer : m.out = target
  range : m.out ≤ 2^h
  num_size : m.out.size ≤ h+1
  error : |(m.out : ℝ) / ((2^h : ℕ) : ℝ) - Real.exp (-π * (x : ℝ))| ≤ (1/2 : ℝ)^h
  integer_cost : Fits m (polynomial (w+h))
  numerator : q.out.num = (m.out : ℤ)
  denominator : q.out.den = 2^h
  den_size : q.out.den.size = h+1
  width : q.out.width = h+1
  value : q.out.val = (m.out : ℚ) / ((2^h : ℕ) : ℚ)
  fraction_error : |(q.out.val : ℝ) - Real.exp (-π * (x : ℝ))| ≤ (1/2 : ℝ)^h
  fraction_cost : FitsQ q (polynomial (w+h))

private theorem certify {w h : ℕ} {x : ℚ} {target : ℕ} {m : Eval ℕ}
    (eq : m.out = target) (spec : m.out ≤ 2^h ∧
      |(m.out : ℝ) / ((2^h : ℕ) : ℝ) - Real.exp (-π * (x : ℝ))| ≤ (1/2 : ℝ)^h)
    (cost : Fits m (price (w+h))) (full : FitsQ (attachDen h m) (price (w+h))) :
    Certified w h x target m (attachDen h m) := by
  rw [price_eq_polynomial] at cost full
  obtain ⟨num, den, ds⟩ := attachDen_words h m
  have ns := Nat.size_le_size spec.1
  rw [Nat.size_pow] at ns
  have width : (attachDen h m).out.width = h+1 := by
    rw [Frac.width, num, Int.natAbs_natCast, ds, max_eq_right ns]
  have val : (attachDen h m).out.val = (m.out : ℚ) / ((2^h : ℕ) : ℚ) := by
    rw [Frac.val, num, den, Int.cast_natCast]
  refine ⟨eq, spec.1, ns, spec.2, cost, num, den, ds, width, val, ?_, full⟩
  rw [val, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  exact spec.2

/-- Exact uncut implementation for any precision, including zero. -/
theorem rounded_certified {x : ℚ} {w : ℕ} (hw : HasWidth x w) (h : ℕ) (hx : 0 ≤ x) :
    Certified w h x (roundedCoin h x) (roundedRun h x) (roundedDyadic h x) := by
  apply certify (roundedRun_eq h x) (roundedRun_spec h hx) _ (roundedDyadic_bound hw h)
  exact (roundedRun_bound hw h).mono (by unfold price cutoffPrice; omega)

/-- A certified cutoff coin for all nonnegative exponents and all precisions. -/
theorem cutoff_certified {x : ℚ} {w : ℕ} (hw : HasWidth x w) (h : ℕ) (hx : 0 ≤ x) :
    Certified w h x (if (h : ℚ) ≤ x then 0 else roundedCoin h x)
      (cutoffRun h x) (cutoffDyadic h x) := by
  apply certify (cutoffRun_eq h x) (cutoffRun_spec h hx) _ (cutoffDyadic_bound hw h)
  exact (cutoffRun_bound hw h).mono (by unfold price; omega)

/-- At every positive precision the two exact integer targets coincide. -/
theorem cutoff_certified_of_pos {x : ℚ} {w h : ℕ} (hw : HasWidth x w)
    (hp : 0 < h) (hx : 0 ≤ x) :
    Certified w h x (roundedCoin h x) (cutoffRun h x) (cutoffDyadic h x) := by
  have c := cutoff_certified hw h hx
  rw [← cutoffRun_eq, cutoffRun_eq_of_pos hp] at c
  exact c

/-- Using the least common width removes the width hypothesis entirely. -/
theorem reference (h : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    Certified (inputWidth x) h x (roundedCoin h x) (roundedRun h x) (roundedDyadic h x) ∧
    Certified (inputWidth x) h x (if (h : ℚ) ≤ x then 0 else roundedCoin h x)
      (cutoffRun h x) (cutoffDyadic h x) :=
  ⟨rounded_certified (hasWidth x) h hx, cutoff_certified (hasWidth x) h hx⟩

theorem denominator_ops (h : ℕ) : (Trace.doubleLoop h).ops = 3*h+2 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [Trace.doubleLoop, Trace.loopFrame, Nat.succ_ne_zero, ite_false, ih]
    omega

theorem attachDen_ops (h m) : (attachDen h m).ops = m.ops+3*h+5 := by
  simp only [attachDen, denominator_ops]
  omega

/-- The early exit uses constant arithmetic work for the integer and
linear work for the fraction. Both retain the input width in their bit bound. -/
theorem cutoff_fast {x : ℚ} {w h : ℕ} (hw : HasWidth x w) (hx : (h : ℚ) ≤ x) :
    (cutoffRun h x).out = 0 ∧ (cutoffRun h x).ops = 9 ∧
    Fits (cutoffRun h x) (w+h+10) ∧
    (cutoffDyadic h x).ops = 3*h+14 ∧ FitsQ (cutoffDyadic h x) (w+4*h+16) := by
  obtain ⟨eq, op⟩ := cutoffRun_of_ge hx
  have yes := (cutoffTest_eq h x).mpr hx
  have small : Fits (cutoffRun h x) (w+h+10) := by
    apply (branch_fits (cutoffTest_bound hw h) (t := fun _ => ⟨0,1,1,1⟩)
      (f := fun _ => roundedRun h x) (b := 1) (fun _ => by unfold Fits; decide)
      (fun no => by rw [yes] at no; contradiction)).mono
    omega
  refine ⟨eq, op, small, ?_, ?_⟩
  · rw [cutoffDyadic, attachDen_ops, op]
    omega
  · exact (attachDen_bound small (cutoffRun_range h x).2).2.mono (by omega)

/-- This is precisely the branch used in the supplied scalar sampler.
The statement concerns the numerator once the rational exponent is available. -/
theorem scalar_numerator (d : GDD.Sampling.ScalarDomain) (q : ℚ) (h : ℕ) (k : ℤ) :
    (cutoffRun h (GDD.Sampling.scalarRelativeExponent d q k)).out =
      GDD.Sampling.scalarCutoffNumerator d q h (roundedCoin h) k :=
  cutoffRun_eq h _

end CVPRelease.Coin
