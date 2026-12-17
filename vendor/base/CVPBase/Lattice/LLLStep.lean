/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.CachedReduction
public import CVPBase.Lattice.LLLSearch
public import CVPBase.Lattice.LLLPotential

/-!
# One pass of LLL with an integer change of coordinates

Materialize the size-reduced basis and its integer change matrix together.
The failure scan builds a fresh cache for that reduced basis. Spectral
data from an earlier basis are never used to decide an exchange.
-/

@[expose] public section

namespace CVPBase

variable {m n : ℕ}

/-- A candidate basis, its change of coordinates from the input, and the
number of adjacent exchanges already made. -/
structure LLLState (m n : ℕ) where
  /-- Current columns in the original ambient space. -/
  basis : Matrix (Fin m) (Fin n) ℚ
  /-- Maps coefficients of the current columns into the original coordinates. -/
  change : Matrix (Fin n) (Fin n) ℤ
  /-- The number of exchanges, excluding size-reduction passes. -/
  swaps : ℕ

/-- Evaluate every entry once before the next pass, so successive integer
matrix products do not build a chain of unevaluated entry functions. -/
def materializeChange (U : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  let rows := Vector.ofFn fun i => Vector.ofFn (U i)
  Matrix.of fun i j => rows[i][j]

/-- The materialized matrix has the same integer entries. -/
theorem materializeChange_eq (U : Matrix (Fin n) (Fin n) ℤ) : materializeChange U = U := by
  ext i j
  simp only [materializeChange, Matrix.of_apply, Fin.getElem_fin, Vector.getElem_ofFn]

/-- Materialize the reduced basis and subtract each stored correction from
the corresponding column of the identity matrix. -/
def lllReducePass (B : Matrix (Fin m) (Fin n) ℚ) :
    Matrix (Fin m) (Fin n) ℚ × Matrix (Fin n) (Fin n) ℤ :=
  let rows := sizeReduceData B
  (Matrix.of fun r j => rows[j].1[r],
    Matrix.of fun i j => (if i = j then 1 else 0) - rows[j].2[i])

/-- The first result is exactly the specified descending size reduction. -/
theorem lllReducePass_basis (B : Matrix (Fin m) (Fin n) ℚ) :
    (lllReducePass B).1 = sizeReduce B := sizeReduceData_matrix B

/-- The returned change matrix reconstructs every column from the actual input. -/
theorem lllReducePass_change (B : Matrix (Fin m) (Fin n) ℚ) :
    (lllReducePass B).1 = B * (lllReducePass B).2.map (Int.castRingHom ℚ) := by
  apply Matrix.ext_col
  intro j
  let z : Fin n → ℤ := fun i => (sizeReduceData B)[j].2[i]
  have col : (lllReducePass B).2.col j = Pi.single j 1 - z := by
    ext i
    simp [lllReducePass, z, Pi.single_apply]
  change (lllReducePass B).1.col j = latticeMap B ((lllReducePass B).2.col j)
  rw [col, map_sub, latticeMap_single, one_smul]
  have hz : B.col j - (lllReducePass B).1.col j = latticeMap B z :=
    (sizeReduceData_certificate B j).1
  rw [← hz, sub_sub_cancel]

namespace LLLState

/-- The initial basis and the identity change of coefficients. -/
def initial (A : Matrix (Fin m) (Fin n) ℚ) : LLLState m n := ⟨A, 1, 0⟩

/-- Size reduce and accumulate the integer corrections in the original coordinates. -/
def reduce (s : LLLState m n) : LLLState m n :=
  let p := lllReducePass s.basis
  ⟨p.1, materializeChange (s.change * p.2), s.swaps⟩

/-- Exchange the same pair in the basis and in its integer transformation. -/
def exchange (s : LLLState m n) (i j : Fin n) : LLLState m n :=
  ⟨swapColumns s.basis i j, s.change.submatrix id (Equiv.swap i j), s.swaps + 1⟩

/-- Invariants of each state reached from an independent input. -/
structure Represents (A : Matrix (Fin m) (Fin n) ℚ) (s : LLLState m n) : Prop where
  /-- Independent basis in the ambient coordinates. -/
  independent : LinearIndependent ℚ s.basis.col
  /-- Equality of the integer lattices. -/
  same : columnLattice s.basis = columnLattice A
  /-- The accumulated matrix realizes the change of basis. -/
  coordinates : s.basis = A * s.change.map (Int.castRingHom ℚ)

variable {A : Matrix (Fin m) (Fin n) ℚ} {s : LLLState m n}

/-- Independence suffices for the initial state. -/
theorem represents_initial (ha : LinearIndependent ℚ A.col) : Represents A (initial A) := by
  refine ⟨ha, rfl, ?_⟩
  change A = A * (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℚ)
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

/-- Size reduction preserves the representation and composes the change matrices. -/
theorem Represents.reduce (h : Represents A s) : Represents A s.reduce := by
  have hb : s.reduce.basis = sizeReduce s.basis := lllReducePass_basis _
  constructor
  · rw [hb, linearIndependent_sizeReduce_iff]
    exact h.independent
  · rw [hb, columnLattice_sizeReduce, h.same]
  · change (lllReducePass s.basis).1 =
      A * (materializeChange (s.change * (lllReducePass s.basis).2)).map (Int.castRingHom ℚ)
    rw [lllReducePass_change, materializeChange_eq, Matrix.map_mul, ← Matrix.mul_assoc,
      ← h.coordinates]

/-- Column exchange preserves the representation, without a hidden full-rank assumption. -/
theorem Represents.exchange (h : Represents A s) (i j : Fin n) :
    Represents A (s.exchange i j) := by
  refine ⟨linearIndependent_swapColumns s.basis h.independent i j,
    (columnLattice_swapColumns s.basis i j).trans h.same, ?_⟩
  change s.basis.submatrix id (Equiv.swap i j) =
    A * (s.change.submatrix id (Equiv.swap i j)).map (Int.castRingHom ℚ)
  rw [h.coordinates, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]
  rfl

/-- On an independent input the actual returned change is unimodular.
Uniqueness of integer coordinates identifies it with the lattice inclusion witness. -/
theorem Represents.unimodular (h : Represents A s) (ha : LinearIndependent ℚ A.col) :
    |s.change.det| = 1 := by
  obtain ⟨U, hu, he⟩ := (columnLattice_eq_iff_unimodular ha).mp h.same
  have eq : s.change = U := by
    apply Matrix.ext_col
    intro j
    apply latticeMap_injective_iff.mpr ha
    exact congrArg (fun B => Matrix.col B j) (h.coordinates.symm.trans he)
  rw [eq, hu]

/-- A coefficient vector in the new basis maps back to exactly the same rational point. -/
theorem Represents.point (h : Represents A s) (z : Fin n → ℤ) :
    latticeMap s.basis z = latticeMap A (s.change.mulVec z) := by
  rw [h.coordinates, latticeMap_apply, latticeMap_apply, ← Matrix.mulVec_mulVec]
  apply congrArg A.mulVec
  ext i
  simp [Matrix.mulVec, dotProduct]

end LLLState
end CVPBase
