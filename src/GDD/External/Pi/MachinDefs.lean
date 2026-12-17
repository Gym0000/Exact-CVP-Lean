module

public import Mathlib.Data.Rat.BigOperators

/-! Exact rational endpoints of the Machin approximation. -/

public section

namespace GDD.External.Pi

/-- The `n`-term alternating arctangent series evaluated in `ℚ`. -/
@[expose] def arctanPartialSum (x : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, (-1 : ℚ) ^ i * x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℚ)

/-- Lower Machin endpoint at precision `j`, using `2*(j+1)` and `2*(j+1)+1` terms. -/
@[expose] def lo (j : ℕ) : ℚ :=
  16 * arctanPartialSum (1 / 5) (2 * (j + 1)) -
    4 * arctanPartialSum (1 / 239) (2 * (j + 1) + 1)

/-- Upper Machin endpoint at precision `j`, using `2*(j+1)+1` and `2*(j+1)` terms. -/
@[expose] def hi (j : ℕ) : ℚ :=
  16 * arctanPartialSum (1 / 5) (2 * (j + 1) + 1) -
    4 * arctanPartialSum (1 / 239) (2 * (j + 1))

end GDD.External.Pi
