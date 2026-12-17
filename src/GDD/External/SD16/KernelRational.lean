module

public import GDD.External.SD16.Kernel
import Mathlib.Data.Nat.Log

/-! # Rational query matrices for the modular kernel constructor -/

public section

namespace GDD.External.SD16

open GDD.Lattice

variable {n p : ℕ}

/-- Rational matrix returned by modular elimination, if the pivot checks pass. -/
@[expose] def rationalKernelQuery (B : Matrix (Fin n) (Fin n) ℚ) (z : GFH.Residues n p) :
    Option (Matrix (Fin n) (Fin n) ℚ) :=
  (kernelChange z).map fun D => B * (Int.castRingHom ℚ).mapMatrix D

/-- An accepted rational matrix is nonsingular and presents exactly the kernel of the
original rational basis. Hence it also presents a sublattice of the original lattice. -/
theorem rationalKernelQuery_correct [NeZero p] {B Q : Matrix (Fin n) (Fin n) ℚ}
    (hB : B.det ≠ 0) {z : GFH.Residues n p} (hQ : rationalKernelQuery B z = some Q) :
    ∃ hQ' : Q.det ≠ 0, (Basis.ofRat Q hQ').points = kernelLattice (Basis.ofRat B hB) z := by
  unfold rationalKernelQuery at hQ
  obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.mp hQ
  have hd := kernelChange_det_ne_zero hD
  have hQ' : (B * (Int.castRingHom ℚ).mapMatrix D).det ≠ 0 := by
    rw [Matrix.det_mul, ← (Int.castRingHom ℚ).map_det]
    exact mul_ne_zero hB (by change (D.det : ℚ) ≠ 0; exact_mod_cast hd)
  refine ⟨hQ', ?_⟩
  have he : Basis.ofRat (B * (Int.castRingHom ℚ).mapMatrix D) hQ' =
      changeBasis (Basis.ofRat B hB) D hd := by
    apply Basis.ext
    rw [changeBasis_mat, Basis.ofRat_mat, Basis.ofRat_mat]
    change (Rat.castHom ℝ).mapMatrix (B * (Int.castRingHom ℚ).mapMatrix D) = _
    rw [map_mul]
    congr 1
  rw [he, kernelBasis_correct _ hD]

/-- The coefficient `c_k` at a nonpivot column fits in the stipulated residue width.
The bound depends only on the accepted positive modulus. -/
theorem kernelRow_residue_bound [NeZero p] (z : GFH.Residues n p) (j k : Fin n) (h : k ≠ j)
    (inv : ZMod p) :
    0 ≤ kernelRow z j inv k ∧ kernelRow z j inv k < (p : ℤ) ∧
      kernelRow z j inv k < (2 : ℤ) ^ Nat.clog 2 (p + 1) := by
  rw [kernelRow, ite_eq_right h]
  have hv := ZMod.val_lt (-z k * inv)
  have hw := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (p + 1)
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast hv,
    by exact_mod_cast (hv.trans_le (show p ≤ 2 ^ Nat.clog 2 (p + 1) by omega))⟩

end GDD.External.SD16
