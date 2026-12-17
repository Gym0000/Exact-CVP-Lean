module

public import LinftySVP.Algorithm.Parameters
public import LinftySVP.Preprocessing.MatrixEncoding

@[expose] public section


/-!
# Rational scale bounds and a finite multiplicative grid

All data used to generate the grid are rational or natural. The shortest
length occurs only in the coverage proof. The arithmetic formulas below are
not a RAM implementation: instruction and workspace costs belong to T23.
-/

namespace LinftySVP.Algorithm

open scoped BigOperators
open FasterSVP.GDD26 (encRat size)

variable {n : ℕ}

/-! ## Encoding lengths of every candidate, including incorrect scales -/

/-! ## Widths and prime targets on every candidate scale -/

/-- An explicit polynomial for the determinant's canonical encoding. -/
def determinantEncodingBound (B : RationalBasis n) : ℕ :=
  2 * (n * n + n * size B) + 4 * (n * (size B + 1) + 1) + 3

/-- A single polynomial in dimension and the frozen input encoding length. -/
def candidateEncodingBound (B : RationalBasis n) : ℕ :=
  2 * n + 312 * size B ^ 4 + 14 +
    54 * (n + size B + 1) ^ 7 * (4 * n ^ 3 + 12)

end LinftySVP.Algorithm
