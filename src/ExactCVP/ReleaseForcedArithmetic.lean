import ExactCVP.ReleaseForcedGeometry

/-! # Executable integer arithmetic for a kernel query

These operations use a finite list of indices, integer arithmetic, and the Bézout
coefficient of the pivot. Their specifications connect them to the upstream
finite-set and matrix operations used in the probability proof.
-/

namespace CVPRelease.Forced

open GDD.External GDD.External.SD16
open scoped Matrix

variable {n p : ℕ}

/-- Scan the coordinates from left to right, skipping zeros. -/
def firstIndex (v : Fin n → ℕ) : Option (Fin n) :=
  (List.finRange n).find? fun i => if v i = 0 then false else true

theorem firstIndex_eq {α : Type*} [Zero α] [DecidableEq α] (x : Fin n → α)
    (v : Fin n → ℕ) (hv : ∀ i, v i = 0 ↔ x i = 0) :
    firstIndex v = firstNonzero x := by
  apply Option.ext
  intro i
  rw [firstIndex, ← List.ofFn_id, firstNonzero_eq_some_iff]
  have he := List.find?_ofFn_eq_some_of_injective (i := i)
    (p := fun j => if v j = 0 then false else true) Function.injective_id
  simpa [hv] using he

/-- Integer entries of the identity matrix. -/
def identityEntries (n : ℕ) : IntMatrix n :=
  fun i j => if i = j then 1 else 0

theorem identityEntries_eq (n : ℕ) : identityEntries n = 1 := by
  ext i j
  rw [identityEntries, Matrix.one_apply]

/-- Replace the pivot row, using the extended gcd coefficient to reduce off-diagonal
entries modulo the positive modulus. -/
def pivotEntries (z : GFH.Residues n p) (j : Fin n) : IntMatrix n :=
  fun i k =>
    if i = j then
      if k = j then (p : ℤ)
      else (-(↑(z k).val : ℤ) * Nat.gcdA (z j).val p) % p
    else identityEntries n i k

theorem pivotEntries_eq [NeZero p] (z : GFH.Residues n p) (j : Fin n) :
    pivotEntries z j = kernelMatrix z j (z j)⁻¹ := by
  have hinv : (Nat.gcdA (z j).val p : ZMod p) = (z j)⁻¹ := by
    cases p with
    | zero => exact False.elim (NeZero.ne 0 rfl)
    | succ => rfl
  ext i k
  rw [pivotEntries, identityEntries_eq, kernelMatrix, Matrix.updateRow_apply,
    kernelRow, ← ZMod.val_intCast, Int.cast_mul, Int.cast_neg, Int.cast_natCast,
    ZMod.natCast_zmod_val, hinv]

/-- Compute the change of basis. Coprimality suffices for the inverse check. -/
def computeChange (z : GFH.Residues n p) : Option (IntMatrix n) :=
  match firstIndex (fun i => (z i).val) with
  | none => some (identityEntries n)
  | some j => if (z j).val.Coprime p then some (pivotEntries z j) else none

theorem computeChange_eq [NeZero p] (z : GFH.Residues n p) :
    computeChange z = kernelChange z := by
  rw [computeChange, firstIndex_eq z _ (fun i => ZMod.val_eq_zero (z i))]
  cases hj : firstNonzero z with
  | none =>
    have hz := firstNonzero_eq_none_iff.mp hj
    rw [hz, kernelChange_zero, identityEntries_eq]
  | some j =>
    by_cases h : (z j).val.Coprime p
    · have hu : IsUnit (z j) := by
        simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime _ _).mpr h
      rw [kernelChange_unit hj hu]
      dsimp only
      rw [ite_eq_left h, pivotEntries_eq]
    · have hu : ¬ IsUnit (z j) := fun hu => h ((ZMod.isUnit_iff_coprime _ _).mp (by
        simpa only [ZMod.natCast_zmod_val] using hu))
      rw [kernelChange_nonunit hj hu]
      dsimp only
      rw [ite_eq_right h]

/-- Integer dot products for the pullback into the original basis. -/
def computeImage (D : IntMatrix n) (c : Coeff n) : Coeff n :=
  fun i => (List.finRange n).foldr (fun j acc => D i j * c j + acc) 0

theorem computeImage_eq (D : IntMatrix n) (c : Coeff n) : computeImage D c = D *ᵥ c := by
  have sum_eq {m : ℕ} (f : Fin m → ℤ) :
      (List.finRange m).foldr (fun j acc => f j + acc) 0 = ∑ j, f j := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.finRange_succ, List.foldr_cons, List.foldr_map, Fin.sum_univ_succ]
      exact congrArg (f 0 + ·) (ih (fun j => f j.succ))
  exact funext fun i => sum_eq (fun j => D i j * c j)

/-- Gcd of all coordinates, including the empty and all-zero cases. -/
def computeGcd (x : Coeff n) : ℤ :=
  (List.finRange n).foldr (fun i g => (Int.gcd (x i) g : ℤ)) 0

theorem computeGcd_eq (x : Coeff n) : computeGcd x = Finset.univ.gcd x := by
  have aux (l : List (Fin n)) :
      l.foldr (fun i g => (Int.gcd (x i) g : ℤ)) 0 = l.toFinset.gcd x := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, ih, Int.coe_gcd, List.toFinset_cons, Finset.gcd_insert]
  rw [computeGcd, aux, List.toFinset_finRange]

/-- Divide out the gcd, then make the first nonzero coordinate positive. -/
def computeCore (x : Coeff n) : Coeff n :=
  let g := computeGcd x
  if g = 0 then fun _ => 0
  else
    let u := fun i => x i / g
    match firstIndex (fun i => (u i).natAbs) with
    | none => u
    | some j => if u j < 0 then fun i => -u i else u

theorem computeCore_eq (x : Coeff n) : computeCore x = coreCoords x := by
  unfold computeCore
  dsimp only
  rw [computeGcd_eq]
  by_cases hg : Finset.univ.gcd x = 0
  · have hx : x = 0 := funext fun i => Finset.gcd_eq_zero_iff.mp hg i (Finset.mem_univ i)
    rw [ite_eq_left hg, hx, coreCoords_zero]
    rfl
  rw [ite_eq_right hg]
  unfold coreCoords CvprFasterSVP.GDD26.primitiveCoeffs
  let u := fun i => x i / Finset.univ.gcd x
  have h := firstIndex_eq u (fun i => (u i).natAbs) (fun _ => Int.natAbs_eq_zero)
  dsimp only
  rw [h]
  rfl

/-- Response decoder for the matrix saved at the time of the query. -/
def computeDecode (D : IntMatrix n) (c : Coeff n) : Coeff n :=
  computeCore (computeImage D c)

theorem computeDecode_eq (D : IntMatrix n) : computeDecode D = decode D := by
  funext c
  rw [computeDecode, computeCore_eq, computeImage_eq, decode]

end CVPRelease.Forced
