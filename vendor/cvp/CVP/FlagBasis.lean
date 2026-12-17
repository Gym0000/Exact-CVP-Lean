module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NormNum

/-!
# One integral change of coordinates for every threshold

The selected samples are the columns of `B A`. Given integer inverses `U,V`
such that `U A` is upper triangular with nonzero diagonal, `B V` gives
the saturated lattice at every prefix of the sample flag. No assumption is
made that the samples generate the lattice over the integers. This is the
mathematical consumer of the row Hermite computation in the preprocessing
argument. Finding the matrices and bounding its cost are separate tasks.
-/

@[expose] public section
noncomputable section

namespace CVP.FlagBasis

open scoped Matrix InnerProductSpace
open InnerProductSpace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : (Fin n → ℝ) →ₗ[ℝ] E) {A U V T : Matrix (Fin n) (Fin n) ℤ}

/-- Right multiplication on the coefficients of a possibly rectangular basis. -/
def transform (A : Matrix (Fin n) (Fin n) ℤ) : (Fin n → ℝ) →ₗ[ℝ] E :=
  B.comp ((Int.castRingHom ℝ).mapMatrix A).mulVecLin

def column (i : Fin n) : E := B (Pi.single i 1)

/-- Real span of the first `k` columns, including the empty prefix. -/
def flag (k : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ (column B '' {i | i.val < k})

def lattice : Set E := {x | ∃ z : Fin n → ℤ, B (fun i => (z i : ℝ)) = x}

/-- Integer combinations supported on the first `k` columns. -/
def integerPrefix (k : ℕ) : Set E :=
  {x | ∃ z : Fin n → ℤ, (∀ i, k ≤ i.val → z i = 0) ∧ B (fun i => (z i : ℝ)) = x}

theorem transform_mul (A T : Matrix (Fin n) (Fin n) ℤ) :
    transform (transform B A) T = transform B (A * T) := by
  rw [transform, transform, transform, map_mul, Matrix.mulVecLin_mul]
  rfl

@[simp] theorem transform_one : transform B 1 = B := by
  rw [transform, map_one, Matrix.mulVecLin_one, LinearMap.comp_id]

theorem transform_int (A : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℤ) :
    transform B A (fun i => (z i : ℝ)) = B (fun i => ((A *ᵥ z) i : ℝ)) := by
  rw [transform, LinearMap.comp_apply, Matrix.mulVecLin_apply, RingHom.mapMatrix_apply]
  exact congrArg B (funext fun i => ((Int.castRingHom ℝ).map_mulVec A z i).symm)

theorem transform_injective (hB : Function.Injective B) (hUV : U * V = 1) :
    Function.Injective (transform B V) := by
  intro x y h
  have h' := hB h
  have left : Function.LeftInverse ((Int.castRingHom ℝ).mapMatrix U).mulVecLin
      ((Int.castRingHom ℝ).mapMatrix V).mulVecLin := by
    intro z
    rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, ← map_mul, hUV,
      map_one, Matrix.mulVecLin_one, LinearMap.id_apply]
  exact left.injective h'

theorem lattice_transform (hVU : V * U = 1) : lattice (transform B V) = lattice B := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    exact ⟨V *ᵥ z, (transform_int B V z).symm⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨U *ᵥ z, by rw [transform_int, Matrix.mulVec_mulVec, hVU, Matrix.one_mulVec]⟩

private theorem expand (x : Fin n → ℝ) : B x = ∑ i, x i • column B i := by
  simp_rw [column, ← map_smul, ← map_sum]
  refine congrArg B (funext fun j => ?_)
  simp_rw [← Pi.single_smul', smul_eq_mul, mul_one, Finset.sum_apply]
  exact (Fintype.sum_pi_single j x).symm

private theorem column_mem {k : ℕ} {i : Fin n} (hi : i.val < k) : column B i ∈ flag B k :=
  Submodule.subset_span ⟨i, hi, rfl⟩

theorem flag_mono {a b : ℕ} (hab : a ≤ b) : flag B a ≤ flag B b :=
  Submodule.span_mono (Set.image_mono fun _ hi => lt_of_lt_of_le hi hab)

/-- Membership in a real prefix forces the later coordinates to vanish.
Injectivity is the only rank hypothesis. -/
theorem mem_flag_iff (hB : Function.Injective B) (k : ℕ) (z : Fin n → ℝ) :
    B z ∈ flag B k ↔ ∀ i, k ≤ i.val → z i = 0 := by
  constructor
  · have lifted : ∀ y ∈ flag B k,
        ∃ x : Fin n → ℝ, (∀ i, k ≤ i.val → x i = 0) ∧ B x = y := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, hi, rfl⟩ := hy
        refine ⟨Pi.single i 1, fun j hj => Pi.single_eq_of_ne ?_ _, rfl⟩
        exact fun h => (not_lt.mpr hj) (h.symm ▸ hi)
      | zero => exact ⟨0, fun _ _ => rfl, map_zero B⟩
      | add a b _ _ ha hb =>
        obtain ⟨x, hx, rfl⟩ := ha
        obtain ⟨y, hy, rfl⟩ := hb
        exact ⟨x+y, fun i hi => by simp [hx i hi, hy i hi], map_add B x y⟩
      | smul a b _ hb =>
        obtain ⟨x, hx, rfl⟩ := hb
        exact ⟨a • x, fun i hi => by simp [hx i hi], map_smul B a x⟩
    intro hz
    obtain ⟨x, hx, he⟩ := lifted _ hz
    exact hB he ▸ hx
  · intro hz
    rw [expand]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i.val < k
    · exact Submodule.smul_mem _ _ (column_mem B hi)
    · rw [hz i (le_of_not_gt hi), zero_smul]
      exact Submodule.zero_mem _

theorem integerPrefix_eq_inter (hB : Function.Injective B) (k : ℕ) :
    integerPrefix B k = lattice B ∩ (flag B k : Set E) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, rfl⟩, (mem_flag_iff B hB k _).mpr (fun i hi => by simp [hz i hi])⟩
  · rintro ⟨⟨z, rfl⟩, hx⟩
    have h := (mem_flag_iff B hB k _).mp hx
    exact ⟨z, fun i hi => Int.cast_eq_zero.mp (h i hi), rfl⟩

/-- The off-diagonal part uses strictly earlier columns. -/
theorem triangular_remainder (hT : ∀ i j, j < i → T i j = 0) (j : Fin n) :
    column (transform B T) j - (T j j : ℝ) • column B j ∈ flag B j.val := by
  have col : column (transform B T) j = ∑ i, (T i j : ℝ) • column B i := by
    rw [column, transform, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_single_one, expand]
    rfl
  rw [col, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun i hi => ?_
  rcases (Finset.mem_erase.mp hi).1.lt_or_gt with hij | hji
  · exact Submodule.smul_mem _ _ (column_mem B hij)
  · rw [hT i j hji, Int.cast_zero, zero_smul]
    exact Submodule.zero_mem _

/-- The diagonal entries need only be nonzero, not units. -/
theorem triangular_flag (hT : ∀ i j, j < i → T i j = 0) (hd : ∀ i, T i i ≠ 0)
    (k : ℕ) : flag (transform B T) k = flag B k := by
  induction k with
  | zero => simp [flag]
  | succ k ih =>
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      exact ((flag B (k+1)).sub_mem_iff_left
        (Submodule.smul_mem _ (T j j : ℝ) (column_mem B hj))).mp
          (flag_mono B (le_of_lt hj) (triangular_remainder B hT j))
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      have hmem : flag B j.val ≤ flag (transform B T) (k + 1) := by
        apply le_trans (flag_mono B (Nat.le_of_lt_succ hj))
        rw [← ih]
        exact flag_mono _ (Nat.le_succ _)
      exact ((flag (transform B T) (k + 1)).smul_mem_iff (Int.cast_ne_zero.mpr (hd j) :
        (T j j : ℝ) ≠ 0)).mp (((flag (transform B T) (k + 1)).sub_mem_iff_right
          (column_mem _ hj)).mp (hmem (triangular_remainder B hT j)))

private theorem gs_inner_flag (j : Fin n) {y : E} (hy : y ∈ flag B j.val) :
    ⟪gramSchmidt ℝ (column B) j, y⟫_ℝ = 0 := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact gramSchmidt_inv_triangular ℝ (column B) (show i < j from hi)
  | zero => exact inner_zero_right _
  | add _ _ _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
  | smul _ _ _ hx => rw [real_inner_smul_right, hx, mul_zero]

private theorem gs_inner_column (f : Fin n → E) (j : Fin n) :
    ⟪gramSchmidt ℝ f j, f j⟫_ℝ = ‖gramSchmidt ℝ f j‖ ^ 2 := by
  rw [gramSchmidt_def' ℝ f j, inner_add_right, real_inner_self_eq_norm_sq, inner_sum,
    add_eq_left]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Submodule.starProjection_singleton, real_inner_smul_right,
    gramSchmidt_orthogonal ℝ f (Finset.mem_Iio.mp hi).ne', mul_zero]

/-- The integral diagonal has magnitude at least one, so the orthogonal
length of the new basis column is bounded by the corresponding sample. -/
theorem triangular_gramSchmidt_le (hT : ∀ i j, j < i → T i j = 0)
    (hd : ∀ i, T i i ≠ 0) (j : Fin n) :
    ‖gramSchmidt ℝ (column B) j‖ ≤ ‖column (transform B T) j‖ := by
  have h := gs_inner_flag B j (triangular_remainder B hT j)
  rw [inner_sub_right, real_inner_smul_right, gs_inner_column, sub_eq_zero] at h
  have bound := abs_real_inner_le_norm (gramSchmidt ℝ (column B) j) (column (transform B T) j)
  rw [h, abs_mul, abs_pow, abs_norm] at bound
  have hone : (1 : ℝ) ≤ |(T j j : ℝ)| := by exact_mod_cast Int.one_le_abs (hd j)
  rcases (norm_nonneg (gramSchmidt ℝ (column B) j)).eq_or_lt with hzero | hpos
  · exact hzero ▸ norm_nonneg _
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [← sq]
  exact (le_mul_of_one_le_left (sq_nonneg _) hone).trans bound

/-- A single verified row transformation works for every prefix at once.
`A` gives the selected columns, `U` is the row operation and `V` its integral
inverse. The right-hand side of the intersection identity uses `B V`,
even when the columns of `B A` generate a proper sublattice. -/
theorem row_hnf_flag (hB : Function.Injective B) (hUV : U * V = 1) (hVU : V * U = 1)
    (upper : ∀ i j, j < i → (U * A) i j = 0) (diag : ∀ i, (U * A) i i ≠ 0) :
    Function.Injective (transform B V) ∧ lattice (transform B V) = lattice B ∧
      (∀ k : ℕ, flag (transform B A) k = flag (transform B V) k ∧
        lattice B ∩ (flag (transform B A) k : Set E) = integerPrefix (transform B V) k) ∧
      ∀ j : Fin n, ‖gramSchmidt ℝ (column (transform B V)) j‖ ≤
        ‖column (transform B A) j‖ := by
  have inj := transform_injective B hB hUV
  have lat := lattice_transform B hVU
  have sample : transform (transform B V) (U * A) = transform B A := by
    rw [transform_mul, ← mul_assoc, hVU, one_mul]
  refine ⟨inj, lat, fun k => ?_, fun j => ?_⟩
  · have span := triangular_flag (transform B V) upper diag k
    rw [sample] at span
    exact ⟨span, by rw [integerPrefix_eq_inter _ inj, lat, span]⟩
  · rw [← sample]
    exact triangular_gramSchmidt_le _ upper diag j

end CVP.FlagBasis
