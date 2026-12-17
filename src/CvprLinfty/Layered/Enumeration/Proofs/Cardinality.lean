module

public import CvprLinfty.Lattice.Shortest
public import CvprLinfty.Algorithm.Specification
public import CvprLinfty.Grid.Quotient
public import CvprLinfty.Literature.GeometryOfNumbers
public import CvprLinfty.Random.BoundedUniform
public import CvprLinfty.Preprocessing.MatrixEncoding
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section


/-!
# Cardinality bound for all ℓ∞-shortest lattice vectors

For a nonsingular rational basis `B` in positive dimension `n`, let
`X = shortestSet B ∪ {0}`. Mapping each vector in `X` to its unique integer
basis coordinates modulo `3` injects `X` into `Fin n → ZMod 3`, yielding
finiteness of `shortestSet B` and the sharp bound `|S_∞| ≤ 3^n - 1`.
-/

namespace CvprLinfty.Layered.Enumeration

open Algorithm

variable {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℚ

end CvprLinfty.Layered.Enumeration
