module

public import LinftySVP.Lattice.Basic
public import FastersvpLean.GDD26.A4Math

@[expose] public section


/-!
# Geometric preprocessing and the coordinate radius of a basis cell

This is the analysis interface for T08/T09. It uses the frozen rational column
basis, Euclidean successive minimum and Gram--Schmidt definitions. Existence
below is mathematical existence, with no algorithm or encoding assertion.
No second definition of a fundamental cell is introduced: the radius theorem
applies directly to `realBasis B` and coefficients in `[0,1)`.
-/

noncomputable section

namespace LinftySVP.Preprocessing

open FasterSVP.GDD26
open FasterSVP.GDD26.A4Math

/-- The factor in Lemma 3.1, also defined in dimensions at most three. -/
def reductionFactor (n : ℕ) : ℝ := 2 * ((n : ℝ) + 1)

end LinftySVP.Preprocessing
