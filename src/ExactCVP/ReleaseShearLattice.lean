import ExactCVP.ReleaseShearMatrix

/-!
# Columns and the ambient level subgroup

The coefficient-level description works for any real linear map. When the
input columns are independent, their integer image has canonical coordinates,
so the same subgroup can also be formed inside the original lattice.
-/

noncomputable section
namespace CVPRelease.Shear

open CVP.BinaryFiber CVP.CircleKeys CVP.FlagBasis
open scoped Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section General

variable {n : ℕ} (B : (Fin n → ℝ) →ₗ[ℝ] E)

theorem expand (v : Fin n → ℝ) : B v = ∑ i, v i • column B i := by
  simp_rw [column, ← map_smul, ← map_sum]
  refine congrArg B (funext fun i => ?_)
  simp_rw [← Pi.single_smul', smul_eq_mul, mul_one, Finset.sum_apply]
  exact (Fintype.sum_pi_single i v).symm

theorem column_transform (A : Matrix (Fin n) (Fin n) ℤ) (c : Fin n) :
    column (transform B A) c = ∑ r, (A r c : ℝ) • column B r := by
  rw [column, transform, LinearMap.comp_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one, expand]
  rfl

/-- Evaluation of integer coefficients in the ambient real space. -/
def evalInt : (Fin n → ℤ) →+ E where
  toFun z := B (fun i => (z i : ℝ))
  map_zero' := by simp only [Pi.zero_apply, Int.cast_zero]; exact map_zero B
  map_add' x y := by
    rw [← map_add]
    exact congrArg B (funext fun i => Int.cast_add (x i) (y i))

/-- The subgroup whose underlying set is the lattice of the columns. -/
def latticeGroup : AddSubgroup E := (evalInt B).range

theorem coe_latticeGroup : (latticeGroup B : Set E) = lattice B := rfl

theorem evalInt_injective (hB : Function.Injective B) : Function.Injective (evalInt B) := by
  intro x y h
  exact funext fun i => Int.cast_injective (α := ℝ) (congrFun (hB h) i)

/-- Canonical flat integer coordinates on the original lattice. -/
def coords (hB : Function.Injective B) : latticeGroup B ≃+ (Fin n → ℤ) :=
  (AddEquiv.ofBijective (evalInt B).rangeRestrict
    ⟨fun _ _ h => evalInt_injective B hB (congrArg Subtype.val h),
      (evalInt B).rangeRestrict_surjective⟩).symm

theorem coords_symm (hB : Function.Injective B) (z : Fin n → ℤ) :
    ((coords B hB).symm z : E) = evalInt B z := rfl

theorem evalInt_coords (hB : Function.Injective B) (x : latticeGroup B) :
    evalInt B (coords B hB x) = (x : E) := by
  rw [← coords_symm B hB, AddEquiv.symm_apply_apply]

end General

variable {d m : ℕ} (B : (Fin (15*d+m) → ℝ) →ₗ[ℝ] E) (M : Maps (15*d) m) (j : ℕ)

/-- The prefix columns are exactly the prescribed multiples. -/
theorem column_left (i : Fin (15*d)) :
    column (transform B (T M j)) (i.castAdd m) =
      (2 : ℝ)^visits d j i • column B (i.castAdd m) := by
  rw [column_transform, Fin.sum_univ_add]
  simp [ite_smul, apply_ite]

/-- Each suffix column gains the integer lift of the corresponding binary column. -/
theorem column_right (k : Fin m) :
    column (transform B (T M j)) (k.natAdd (15*d)) =
      column B (k.natAdd (15*d)) +
        ∑ i : Fin (15*d), ((M i k).val : ℝ) • column B (i.castAdd m) := by
  rw [column_transform, Fin.sum_univ_add, add_comm]
  simp [ite_smul, apply_ite]

/-- Over the reals the coefficient matrix is invertible at every level. -/
theorem transform_T_injective (hB : Function.Injective B) :
    Function.Injective (transform B (T M j)) := by
  have h : IsUnit ((Int.castRingHom ℝ).mapMatrix (T M j)) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, det_T, map_pow, map_ofNat]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)).pow _
  exact hB.comp (Matrix.mulVec_injective_of_isUnit h)

/-- The transformed lattice is exactly the evaluation of the coefficient level. -/
theorem lattice_eq_level :
    lattice (transform B (T M j)) =
      {x | ∃ z ∈ level (e d m) M j, B (fun i => (z i : ℝ)) = x} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨T M j *ᵥ z, (mem_level_iff M j _).mpr ⟨z, rfl⟩, (transform_int B _ z).symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, rfl⟩ := (mem_level_iff M j x).mp hx
    exact ⟨z, transform_int B _ z⟩

theorem latticeGroup_transform :
    latticeGroup (transform B (T M j)) = (level (e d m) M j).map (evalInt B) :=
  SetLike.coe_injective (lattice_eq_level B M j)

theorem lattice_subset : lattice (transform B (T M j)) ⊆ lattice B := by
  rw [lattice_eq_level]
  rintro _ ⟨z, _, rfl⟩
  exact ⟨z, rfl⟩

theorem evalInt_mem_lattice_iff (hB : Function.Injective B) (z : Fin (15*d+m) → ℤ) :
    evalInt B z ∈ lattice (transform B (T M j)) ↔ z ∈ level (e d m) M j := by
  rw [lattice_eq_level]
  exact ⟨fun ⟨_, hx, he⟩ => evalInt_injective B hB he ▸ hx, fun hz => ⟨z, hz, rfl⟩⟩

/-- Pulling back the circular key along flat coordinates just reindexes
the membership test. -/
theorem mem_level_trans {G : Type*} [AddCommGroup G] (c : G ≃+ (Fin (15*d+m) → ℤ)) (x : G) :
    x ∈ level (c.trans (e d m)) M j ↔ c x ∈ level (e d m) M j := by
  rw [mem_level, mem_level]
  rfl

/-- Identification for a lattice already presented with integer coordinates. -/
theorem latticeGroup_eq_level_of_coords (L : AddSubgroup E) (c : L ≃+ (Fin (15*d+m) → ℤ))
    (hc : ∀ z, (c.symm z : E) = evalInt B z) :
    latticeGroup (transform B (T M j)) = (level (c.trans (e d m)) M j).map L.subtype := by
  rw [latticeGroup_transform]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨c.symm z, (mem_level_trans M j c _).mpr (by rwa [AddEquiv.apply_symm_apply]), hc z⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨c y, (mem_level_trans M j c y).mp hy, by rw [← hc, AddEquiv.symm_apply_apply]; rfl⟩

/-- This is the subgroup used for shifted lattice mass in `CircleKeys`. -/
theorem latticeGroup_eq_level (hB : Function.Injective B) :
    latticeGroup (transform B (T M j)) =
      (level ((coords B hB).trans (e d m)) M j).map (latticeGroup B).subtype :=
  latticeGroup_eq_level_of_coords B M j _ _ (coords_symm B hB)

theorem lattice_eq_mapped_level (hB : Function.Injective B) :
    lattice (transform B (T M j)) =
      ((level ((coords B hB).trans (e d m)) M j).map (latticeGroup B).subtype : Set E) :=
  congrArg (fun L : AddSubgroup E => (L : Set E)) (latticeGroup_eq_level B M j hB)

end CVPRelease.Shear
