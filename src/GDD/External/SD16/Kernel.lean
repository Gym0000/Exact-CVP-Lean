module

public import GDD.External.SD16.Primitive
public import GDD.External.GFH.FiniteField

/-! # Congruence kernels and the modular elimination basis

The constructor works before primality has been established. A failed pivot gcd or inverse
check aborts the query. All correctness statements about returned matrices apply to composite
moduli as well.
-/

public section

namespace GDD.External.SD16

open GDD.Lattice
open scoped Matrix

variable {n p : ℕ}

/-- The congruence homomorphism on integer coordinates for any modulus. -/
def kernelCongruence (z : GFH.Residues n p) : Coeff n →ₗ[ℤ] ZMod p where
  toFun x := ∑ i, z i * (x i : ZMod p)
  map_add' x y := by simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change z i * ((a : ZMod p) * (x i : ZMod p)) =
      (a : ZMod p) * (z i * (x i : ZMod p))
    ring

lemma kernelCongruence_apply (z : GFH.Residues n p) (x : Coeff n) :
    kernelCongruence z x = ∑ i, z i * (x i : ZMod p) := by
  unfold kernelCongruence
  rfl

lemma kernelCongruence_eq_dot [Fact p.Prime] (z : GFH.Residues n p) (x : Coeff n) :
    kernelCongruence z x = GFH.dot (GFH.reduce n p x) z := by
  simp only [kernelCongruence_apply, GFH.dot_apply, GFH.reduce_apply, mul_comm]

/-- The full-rank kernel lattice `L_z` in the original Euclidean coordinates. -/
noncomputable def kernelLattice (B : Basis n) (z : GFH.Residues n p) : Submodule ℤ (E n) :=
  (LinearMap.ker (kernelCongruence z)).map
    ({ toFun := B.point, map_add' := point_add B, map_smul' := point_zsmul B } :
      Coeff n →ₗ[ℤ] E n)

lemma mem_kernelLattice_iff (B : Basis n) (z : GFH.Residues n p) (w : E n) :
    w ∈ kernelLattice B z ↔ ∃ x : Coeff n, kernelCongruence z x = 0 ∧ B.point x = w := by
  unfold kernelLattice
  rfl

@[simp] lemma point_mem_kernelLattice (B : Basis n) (z : GFH.Residues n p) (x : Coeff n) :
    B.point x ∈ kernelLattice B z ↔ kernelCongruence z x = 0 := by
  rw [mem_kernelLattice_iff]
  exact ⟨fun ⟨_, h, he⟩ => B.point_injective he ▸ h, fun h => ⟨x, h, rfl⟩⟩

lemma kernelLattice_le (B : Basis n) (z : GFH.Residues n p) : kernelLattice B z ≤ B.points := by
  intro w hw
  obtain ⟨x, _, rfl⟩ := (mem_kernelLattice_iff B z w).mp hw
  exact B.point_mem x

/-- The pivot row of the integer change of basis, using an inverse certified modulo `p`. -/
@[expose] def kernelRow (z : GFH.Residues n p) (j : Fin n) (inv : ZMod p) : Coeff n :=
  fun k => if k = j then p else (-z k * inv).val

/-- Replace row `j` of the identity by the pivot row. Its columns are the kernel generators. -/
@[expose] def kernelMatrix (z : GFH.Residues n p) (j : Fin n) (inv : ZMod p) :
    Matrix (Fin n) (Fin n) ℤ := (1 : Matrix (Fin n) (Fin n) ℤ).updateRow j (kernelRow z j inv)

lemma kernelMatrix_det (z : GFH.Residues n p) (j : Fin n) (inv : ZMod p) :
    (kernelMatrix z j inv).det = (p : ℤ) := by
  have h : (∑ k, (kernelRow z j inv k) • (1 : Matrix (Fin n) (Fin n) ℤ) k) =
      kernelRow z j inv := by
    funext i
    simp [Finset.sum_apply, Matrix.one_apply, apply_ite]
  rw [kernelMatrix, ← h, Matrix.det_updateRow_sum, Matrix.det_one, kernelRow]
  simp

private lemma kernelMatrix_mulVec_off (z : GFH.Residues n p) (j : Fin n) (inv : ZMod p)
    (x : Coeff n) {i : Fin n} (hi : i ≠ j) : (kernelMatrix z j inv *ᵥ x) i = x i := by
  simp only [kernelMatrix, Matrix.mulVec, Matrix.updateRow_ne hi]
  exact congrFun (Matrix.one_mulVec x) i

private lemma kernelMatrix_mulVec_pivot (z : GFH.Residues n p) (j : Fin n) (inv : ZMod p)
    (x : Coeff n) : (kernelMatrix z j inv *ᵥ x) j =
    (p : ℤ) * x j + ∑ i ∈ Finset.univ.erase j, ((-z i * inv).val : ℤ) * x i := by
  rw [kernelMatrix, Matrix.mulVec, Matrix.updateRow_self, dotProduct,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [kernelRow]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]

lemma kernelCongruence_eq_zero_iff_exists_mulVec [NeZero p] (z : GFH.Residues n p)
    (j : Fin n) (inv : ZMod p) (hinv : z j * inv = 1) (x : Coeff n) :
    kernelCongruence z x = 0 ↔ ∃ x' : Coeff n, kernelMatrix z j inv *ᵥ x' = x := by
  classical
  let s : ℤ := ∑ i ∈ Finset.univ.erase j, ((-z i * inv).val : ℤ) * x i
  have hcast : (s : ZMod p) = -inv * ∑ i ∈ Finset.univ.erase j, z i * (x i : ZMod p) := by
    simp only [s, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hmul : z j * ((x j - s : ℤ) : ZMod p) = kernelCongruence z x := by
    rw [Int.cast_sub, hcast, mul_sub, ← mul_assoc]
    rw [mul_neg, hinv, neg_one_mul, sub_neg_eq_add, kernelCongruence_apply]
    exact Finset.add_sum_erase _ (fun i => z i * (x i : ZMod p)) (Finset.mem_univ j)
  constructor
  · intro hx
    have hzero : ((x j - s : ℤ) : ZMod p) = 0 := by
      calc
        _ = inv * (z j * ((x j - s : ℤ) : ZMod p)) := by
          rw [← mul_assoc, mul_comm inv, hinv, one_mul]
        _ = 0 := by rw [hmul, hx, mul_zero]
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
    refine ⟨Function.update x j a, funext fun i => ?_⟩
    by_cases hi : i = j
    · subst i
      rw [kernelMatrix_mulVec_pivot, Function.update_self]
      have hs : (∑ i ∈ Finset.univ.erase j, ((-z i * inv).val : ℤ) *
          Function.update x j a i) = s := Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [hs, ← ha]
      ring
    · rw [kernelMatrix_mulVec_off _ _ _ _ hi, Function.update_of_ne hi]
  · rintro ⟨x', hx'⟩
    have hs : (∑ i ∈ Finset.univ.erase j, ((-z i * inv).val : ℤ) * x' i) = s := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← congrFun hx' i, kernelMatrix_mulVec_off _ _ _ _ (Finset.mem_erase.mp hi).1]
    have hdiff : x j - s = (p : ℤ) * x' j := by
      rw [← congrFun hx' j, kernelMatrix_mulVec_pivot, hs, add_sub_cancel_right]
    rw [← hmul, hdiff, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, mul_zero]

/-- The queried integer change of basis. `none` means output zero without issuing a query.
The inverse on `ZMod p` uses the Bézout coefficient from extended Euclidean gcd. -/
@[expose] def kernelChange (z : GFH.Residues n p) : Option (Matrix (Fin n) (Fin n) ℤ) :=
  match firstNonzero z with
  | none => some 1
  | some j =>
    if (z j).val.Coprime p then
      let inv := (z j)⁻¹
      if z j * inv = 1 then some (kernelMatrix z j inv) else none
    else none

lemma kernelChange_zero : kernelChange (0 : GFH.Residues n p) = some 1 := by
  simp [kernelChange, firstNonzero_eq_none_iff.mpr (by rfl : (0 : GFH.Residues n p) = 0)]

lemma kernelChange_nonunit [NeZero p] {z : GFH.Residues n p} {j : Fin n}
    (hj : firstNonzero z = some j) (hu : ¬ IsUnit (z j)) : kernelChange z = none := by
  have hn : ¬ (z j).val.Coprime p := fun h => hu (by
    simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime _ _).mpr h)
  simp [kernelChange, hj, hn]

lemma kernelChange_unit [NeZero p] {z : GFH.Residues n p} {j : Fin n}
    (hj : firstNonzero z = some j) (hu : IsUnit (z j)) :
    kernelChange z = some (kernelMatrix z j (z j)⁻¹) := by
  have hg : (z j).val.Coprime p := (ZMod.isUnit_iff_coprime _ _).mp (by
    simpa only [ZMod.natCast_zmod_val] using hu)
  simp [kernelChange, hj, hg, ZMod.mul_inv_of_unit _ hu]

lemma kernelChange_exists_of_prime [Fact p.Prime] (z : GFH.Residues n p) :
    ∃ D, kernelChange z = some D := by
  cases hj : firstNonzero z with
  | none => exact ⟨1, (firstNonzero_eq_none_iff.mp hj).symm ▸ kernelChange_zero⟩
  | some j =>
    exact ⟨_, kernelChange_unit hj (isUnit_iff_ne_zero.mpr (firstNonzero_eq_some_iff.mp hj).1)⟩

/-- Every returned coordinate matrix has the required determinant and generates the kernel. -/
theorem kernelChange_correct [NeZero p] {z : GFH.Residues n p}
    {D : Matrix (Fin n) (Fin n) ℤ} (hD : kernelChange z = some D) :
    D.det = (if z = 0 then 1 else (p : ℤ)) ∧
    ∀ x : Coeff n, kernelCongruence z x = 0 ↔ ∃ x' : Coeff n, D *ᵥ x' = x := by
  cases hj : firstNonzero z with
  | none =>
    have hz := firstNonzero_eq_none_iff.mp hj
    subst z
    simp only [kernelChange_zero, Option.some.injEq] at hD
    subst D
    simp [kernelCongruence_apply]
  | some j =>
    have hj0 := (firstNonzero_eq_some_iff.mp hj).1
    have hz : z ≠ 0 := fun h => hj0 (congrFun h j)
    simp only [kernelChange, hj] at hD
    split at hD
    · split at hD
      · rename_i hinv
        simp only [Option.some.injEq] at hD
        subst D
        exact ⟨by simp [hz, kernelMatrix_det],
          kernelCongruence_eq_zero_iff_exists_mulVec z j _ hinv⟩
      · contradiction
    · contradiction

/-- Multiply a column basis by a nonsingular integer change of coordinates. -/
noncomputable def changeBasis (B : Basis n) (D : Matrix (Fin n) (Fin n) ℤ) (hD : D.det ≠ 0) :
    Basis n where
  mat := B.mat * (Int.castRingHom ℝ).mapMatrix D
  det_ne_zero := by
    rw [Matrix.det_mul, ← (Int.castRingHom ℝ).map_det]
    exact mul_ne_zero B.det_ne_zero (by
      change (D.det : ℝ) ≠ 0
      exact_mod_cast hD)

lemma changeBasis_mat (B : Basis n) (D : Matrix (Fin n) (Fin n) ℤ) (hD : D.det ≠ 0) :
    (changeBasis B D hD).mat = B.mat * (Int.castRingHom ℝ).mapMatrix D := by
  unfold changeBasis
  rfl

lemma changeBasis_point (B : Basis n) (D : Matrix (Fin n) (Fin n) ℤ) (hD : D.det ≠ 0)
    (x : Coeff n) : (changeBasis B D hD).point x = B.point (D *ᵥ x) := by
  ext i
  rw [Basis.point_apply, Basis.point_apply, changeBasis_mat, ← Matrix.mulVec_mulVec]
  have he : (Int.castRingHom ℝ).mapMatrix D *ᵥ (fun j => (x j : ℝ)) =
      fun j => ((D *ᵥ x) j : ℝ) :=
    funext fun j => ((Int.castRingHom ℝ).map_mulVec D x j).symm
  rw [he]

/-- Every accepted query, including for a composite modulus, is a full-rank basis of `L_z`. -/
theorem kernelBasis_correct [NeZero p] (B : Basis n) {z : GFH.Residues n p}
    {D : Matrix (Fin n) (Fin n) ℤ} (hD : kernelChange z = some D) (hd : D.det ≠ 0) :
    (changeBasis B D hd).points = kernelLattice B z := by
  ext w
  rw [Basis.mem_points_iff, mem_kernelLattice_iff]
  simp_rw [changeBasis_point, (kernelChange_correct hD).2]
  exact ⟨fun ⟨x, hx⟩ => ⟨_, ⟨x, rfl⟩, hx⟩,
    fun ⟨_, ⟨x, rfl⟩, hx⟩ => ⟨x, hx⟩⟩

lemma kernelChange_det_ne_zero [NeZero p] {z : GFH.Residues n p}
    {D : Matrix (Fin n) (Fin n) ℤ} (hD : kernelChange z = some D) : D.det ≠ 0 := by
  rw [(kernelChange_correct hD).1]
  split <;> simp [NeZero.ne p]

/-- A full-rank basis of the prime kernel, using the same accepted matrix as `kernelChange`. -/
noncomputable def primeKernelBasis [Fact p.Prime] (B : Basis n) (z : GFH.Residues n p) : Basis n :=
  changeBasis B (kernelChange_exists_of_prime z).choose
    (kernelChange_det_ne_zero (kernelChange_exists_of_prime z).choose_spec)

@[simp] theorem primeKernelBasis_points [Fact p.Prime] (B : Basis n) (z : GFH.Residues n p) :
    (primeKernelBasis B z).points = kernelLattice B z := by
  unfold primeKernelBasis
  exact kernelBasis_correct B (kernelChange_exists_of_prime z).choose_spec _

end GDD.External.SD16
