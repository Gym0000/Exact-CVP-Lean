module

public import FastersvpLean.GDD26.A4MathBounds
public import FastersvpLean.GDD26.A4MathCompletion
public import FastersvpLean.GDD26.A4MathProjection
public import FastersvpLean.GDD26.A4MathGS
public import FastersvpLean.GDD26.A4MathShortest
public import FastersvpLean.GDD26.A4MathSizeReduction

@[expose] public section


/-!
# The geometric iteration of GDD26, Appendix A.4

## Modelling notes

This file uses the project's rational column matrices, intrinsic Gram covolume,
successive minima, and real Gram–Schmidt vectors. A round at zero-based index `j`
has prefix length `j.val` and projected rank `n - j.val`. Its projection is the
explicit rational matrix `I - F (Fᵀ F)⁻¹ Fᵀ`, including the empty prefix.

`RoundSelection` records the mathematical interface of one oracle selection,
primitive completion, and reduction. The selected Gram–Schmidt length may be
smaller than the oracle vector's length because division by the coefficient gcd
shortens it. `iteration_of_selections` proves the abstract iteration from these
round interfaces, using the proved bounds on projected minima and determinants.
It assumes no word-RAM program, running time, or encoding bound.

`GeometricPreprocOk` is exactly the basis, size-reduction, and length part of
`PreprocOk`. Its existence is proved using exact shortest vectors in every
projected rank, followed by integer size reduction preserving all GS vectors.
This gives the stronger geometric bound `lambdaN B0`; multiplication by `H n k`
then gives the advertised statement. This noncomputable existence argument has
no running-time or encoding claim and does not replace the ALNS20 branch in the
word-RAM implementation. The helper files prove projection, scalar bounds,
primitive completion, shortest-vector attainment, and size reduction.
-/

noncomputable section

namespace FasterSVP.GDD26.A4Math

end FasterSVP.GDD26.A4Math
