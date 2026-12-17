module

public import CvprLinfty.Lattice.Shortest
public import CvprLinfty.Analysis.BoxWeights

@[expose] public section


/-!
# The explicit L4 and L5 geometry-of-numbers inputs

L4 is the upper bound in Minkowski's second theorem for the cube, in its
equivalent attained-vector form: there are `n` independent lattice vectors
whose infinity lengths have product at most the covolume. These vectors need
not be a lattice basis. This formulation follows by choosing independent
vectors attaining the successive minima; it introduces no algorithmic claim.
The paper fixes Henk, *Successive minima and lattice points* (2002), as its
source: arXiv:math/0204158v1, Theorem 1.3 (p. 2), applied to `[-1,1]^n`.
The original PDF was checked in this implementation; its SHA256 is
`403d8f400cfd8a823260466713ef90bc7425c5be0677b986388b43da78608b60`.
The consequences below bound the shortest infinity norm and the last
Euclidean successive minimum.

L5 is the Euclidean transference bound from Banaszczyk, *New bounds in some
transference theorems in the geometry of numbers*, Math. Ann. 296 (1993).
Theorem (2.1), p. 631, at `i = n`, is precisely the required bound.
The original scan is provided by Göttingen's GDZ, `PPN235181684_0296/LOG_0038`;
the downloaded PDF SHA256 is
`f00ed8cc0177e85c4864336dd858d6d6fb1bfc44c7d6e7821733563c15498468`.
It uses the frozen Euclidean minima and the already published inverse-transpose
dual basis. Both inputs are explicit structures, never global axioms. They are
proved as `cubeMinkowski_holds` in `CvprLinfty/Layered/Proofs/CubeMinkowski.lean` and
`euclideanTransference_holds` in `CvprLinfty/Layered/Proofs/Banaszczyk/Transference.lean`.
-/

noncomputable section

namespace CvprLinfty

open scoped BigOperators

variable {n : ℕ}

namespace Literature

/-- L5, Banaszczyk's Euclidean transference inequality for a full-rank rational
column lattice and its published inverse-transpose dual. -/
structure EuclideanTransference : Prop where
  transference : ∀ (n : ℕ) (B : RationalBasis n), 1 ≤ n → B.det ≠ 0 →
    CvprFasterSVP.GDD26.lambdaN B *
      CvprFasterSVP.GDD26.lambda1 (Analysis.dualBasis B) ≤ n

namespace CubeMinkowski

end CubeMinkowski

end Literature

end CvprLinfty
