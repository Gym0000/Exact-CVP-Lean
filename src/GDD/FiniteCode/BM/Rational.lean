module

public import GDD.External.Pi.MachinDefs
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Nat.Log

/-! Rational rounding and finite enclosures used by the reference schedule. -/

public section

namespace GDD.FiniteCode.BM

/-- Exact rational dyadic step for the evaluator. -/
@[expose] def rationalStep (t : ℕ) : ℚ := ((2 : ℚ) ^ t)⁻¹

/-- The first `t` terms of the logarithm series in `z = (y-1)/(y+1)`. -/
@[expose] def logSeries (t : ℕ) (y : ℚ) : ℚ :=
  let z := (y - 1) / (y + 1)
  2 * ∑ i ∈ Finset.range t, z ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℚ)

@[expose] def logTail (t : ℕ) : ℚ := 3 * (1 / 3 : ℚ) ^ (2 * t + 1)

/-- Perform a fixed number of exact rational square comparisons. -/
@[expose] def sqrtBisect (x : ℚ) (I : ℚ × ℚ) : ℕ → ℚ × ℚ
  | 0 => I
  | n + 1 =>
    let J := sqrtBisect x I n
    let m := (J.1 + J.2) / 2
    if m ^ 2 ≤ x then (m, J.2) else (J.1, m)

/-- Enclose the square root of `x` on the `2⁻ᵗ` grid with `t + clog₂ M`
comparisons. The initial upper endpoint is a power of two covering `M`. -/
@[expose] def sqrtGrid (t M : ℕ) (x : ℚ) : ℚ × ℚ :=
  let k := Nat.clog 2 M
  sqrtBisect x (0, (2 : ℚ) ^ k) (t + k)

/-- Compute the grid numerator by a rational floor after adding a half step. -/
@[expose] def roundNumerator (p : ℕ) (x : ℚ) : ℤ := ⌊x / rationalStep p + 1 / 2⌋

/-- Round the midpoint of the Machin angle enclosure to the working grid.
One extra bit of Machin precision pays for the rounding. -/
@[expose] def angleApprox (t : ℕ) (v : ℚ) : ℚ :=
  let a := (GDD.External.Pi.lo (t + 1) + GDD.External.Pi.hi (t + 1)) * v
  rationalStep t * (roundNumerator t a : ℚ)

end GDD.FiniteCode.BM
