module

public import CvprLinfty.Algorithm.Specification
public import CvprVendor.GDD26.A4MathCompletion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section


/-!
# L8: weak dyadic prime density

`WeakPrimeDensity` states the following bound with an absolute positive constant
and an absolute threshold: for every `Y` above the threshold, the interval
`[Y, 2*Y]` contains at least `constant * Y / log Y` primes. Natural logarithms
are used throughout this module.

The bound is a weak corollary of classical estimates, for example of Theorem 6.9,
equation (6.5), in Pierre Dusart, *Estimates of some functions over primes
without R.H.*, arXiv:1002.0442v1. This repository proves it from the central
binomial coefficient: `weakPrimeDensity_holds` in
`CvprLinfty/Layered/Proofs/WeakPrimeDensity.lean`.

The closed interval convention is `[Y, 2*Y]`, with exactly `Y+1` integer
candidates. A successful random search and its failure probability are separate
theorems, not fields of this structure. Candidates are tested by Miller–Rabin
rounds (`primeTest` in `CvprLinfty/Layered/Main/Model.lean`), whose error bound is
`millerRabinError_holds` in `CvprLinfty/Layered/Proofs/MillerRabin.lean`.
-/

noncomputable section

namespace CvprLinfty.Literature

open CvprFasterSVP.GDD26 CvprLinfty.Algorithm

/-- The actual finite set counted by the density input. This is a mathematical
reference set, not a proposal to enumerate a large interval on the machine. -/
def primesInDyadicInterval (Y : ℕ) : Finset ℕ :=
  (Finset.Icc Y (2 * Y)).filter Nat.Prime

@[simp] theorem mem_primesInDyadicInterval {Y p : ℕ} :
    p ∈ primesInDyadicInterval Y ↔ Y ≤ p ∧ p ≤ 2 * Y ∧ Nat.Prime p := by
  simp only [primesInDyadicInterval, Finset.mem_filter, Finset.mem_Icc]
  tauto

end CvprLinfty.Literature
