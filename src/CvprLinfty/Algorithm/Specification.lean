module

public import CvprLinfty.Algorithm.Model
public import CvprLinfty.Basic
public import CvprVendor.GDD26.EncodingLemmas

@[expose] public section


/-!
# Public execution and output contracts for infinity-SVP

This module specifies, but does not construct, the final algorithm. A single
deep-embedded program must work for every positive-dimensional nonsingular
rational basis. The mathematical decoder is only an interpretation of an
explicitly stored bit string, never a primitive that computes a lattice vector.

The buffer ABI uses cell 0 for length and cells 1 through length for tagged
bits: 1 means false and 2 means true. In particular, false bits are not absent
sparse cells. Malformed buffers do not constitute outputs. All retained data,
including output buffers, must remain in machine memory until actually erased.
-/

noncomputable section

namespace CvprLinfty.Algorithm

open scoped BigOperators

/-- The frozen binary basis encoding; its length is the input-size parameter. -/
abbrev encodeBasis {n : ℕ} (B : RationalBasis n) : List Bool :=
  CvprFasterSVP.GDD26.encBasis B

abbrev inputSize {n : ℕ} (B : RationalBasis n) : ℕ :=
  CvprFasterSVP.GDD26.size B

/-- Initial memory: a length header followed by nonzero tagged bit cells. -/
def loadBits (x : List Bool) : Memory :=
  Finsupp.single 0 (x.length : ℤ) +
    ∑ i : Fin x.length,
      Finsupp.single (1 + (i : ℕ)) (if x[i] then (2 : ℤ) else 1)

/-- A valid buffer stores every bit, including false, in a nonzero cell. -/
def WellFormedBuffer (m : Memory) : Prop :=
  0 ≤ m 0 ∧ ∀ i : Fin (m 0).toNat, m (1 + (i : ℕ)) = 1 ∨ m (1 + (i : ℕ)) = 2

/-- Semantic observation of the declared buffer, not a free machine instruction. -/
def readBits (m : Memory) : List Bool :=
  List.ofFn fun i : Fin (m 0).toNat => decide (m (1 + (i : ℕ)) = 2)

@[simp] theorem loadBits_header (x : List Bool) : loadBits x 0 = x.length := by
  simp [loadBits]

@[simp] theorem loadBits_bit (x : List Bool) (i : Fin x.length) :
    loadBits x (1 + (i : ℕ)) = if x[i] then (2 : ℤ) else 1 := by
  classical
  simp only [loadBits, Finsupp.add_apply, Finset.sum_apply']
  rw [Finsupp.single_eq_of_ne (by omega : 1 + (i : ℕ) ≠ 0), zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    apply Finsupp.single_eq_of_ne
    intro h
    apply hji
    apply Fin.ext
    omega
  · simp

theorem loadBits_wellFormed (x : List Bool) : WellFormedBuffer (loadBits x) := by
  constructor
  · simp
  · intro i
    have hi : (i : ℕ) < x.length := by simpa using i.isLt
    have h := loadBits_bit x ⟨i, hi⟩
    change loadBits x (1 + (i : ℕ)) = 1 ∨ loadBits x (1 + (i : ℕ)) = 2
    rw [h]
    split <;> simp

@[simp] theorem readBits_loadBits (x : List Bool) : readBits (loadBits x) = x := by
  apply List.ext_getElem
  · simp [readBits]
  · intro i hi hj
    have hix : i < x.length := by simpa [readBits] using hi
    simp only [readBits, List.getElem_ofFn]
    have h := loadBits_bit x ⟨i, hix⟩
    change decide (loadBits x (1 + i) = 2) = x[i]
    rw [h]
    cases x[i] <;> decide

/-- The input domain of the final theorem; no zero-dimensional convention is hidden. -/
def ValidInput {n : ℕ} (B : RationalBasis n) : Prop := 1 ≤ n ∧ B.det ≠ 0

/-- The resource-bounded observation of the actual instruction semantics. -/
def execute (P : Program) (x : List Bool) (fuel : ℕ) : PMF State :=
  CvprFasterSVP.RAM.run P fuel (CvprFasterSVP.RAM.init (loadBits x))

/-- One common envelope for time and space, with uniform coefficient and degree. -/
def exponentialPolyBound (C k n inputLength : ℕ) : ℕ :=
  C * 3 ^ n * (n + inputLength + 1) ^ k

end CvprLinfty.Algorithm
