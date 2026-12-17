import ExactCVP.ReleaseShearLattice

/-!
# Orthogonal projections and Gram–Schmidt vectors

Every prefix span is finite dimensional even when the ambient space is not.
The Gram–Schmidt vector is the orthogonal projection of the column away
from that span. This also handles a column already in the prefix.
-/

noncomputable section
namespace CVPRelease.Shear

open CVP.BinaryFiber CVP.CircleKeys CVP.FlagBasis
open InnerProductSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section General

variable {n : ℕ} (B : (Fin n → ℝ) →ₗ[ℝ] E)

/-- A prefix of a finite list spans a finite dimensional subspace. -/
theorem flag_finiteDimensional (k : ℕ) : FiniteDimensional ℝ (flag B k) :=
  FiniteDimensional.span_of_finite ℝ ((Set.toFinite _).image (column B))

attribute [local instance] flag_finiteDimensional

/-- Orthogonal projection away from the first `k` columns. -/
def project (k : ℕ) : E →L[ℝ] E := (flag B k)ᗮ.starProjection

theorem project_eq_zero {k : ℕ} {x : E} (hx : x ∈ flag B k) : project B k x = 0 :=
  Submodule.starProjection_orthogonal_apply_eq_zero hx

theorem project_eq_of_sub_mem {k : ℕ} {x y : E} (h : x - y ∈ flag B k) :
    project B k x = project B k y := by
  simpa only [map_sub, sub_eq_zero] using project_eq_zero B h

theorem project_congr (C : (Fin n → ℝ) →ₗ[ℝ] E) (k : ℕ) (h : flag B k = flag C k) :
    project B k = project C k := by
  unfold project
  congr 2

theorem gramSchmidt_mem_orthogonal (i : Fin n) :
    gramSchmidt ℝ (column B) i ∈ (flag B i.val)ᗮ := by
  have h : Submodule.IsOrtho (Submodule.span ℝ {gramSchmidt ℝ (column B) i})
      (flag B i.val) := by
    rw [flag, Submodule.isOrtho_span]
    rintro _ (rfl : _ = gramSchmidt ℝ (column B) i) _ ⟨l, hl, rfl⟩
    exact gramSchmidt_inv_triangular ℝ (column B) (show l < i from hl)
  exact h.le (Submodule.mem_span_singleton_self _)

/-- Only earlier Gram–Schmidt vectors are subtracted from the column. -/
theorem column_sub_gramSchmidt_mem (i : Fin n) :
    column B i - gramSchmidt ℝ (column B) i ∈ flag B i.val := by
  change _ ∈ Submodule.span ℝ (column B '' Set.Iio i)
  rw [← span_gramSchmidt_Iio, gramSchmidt_def'' ℝ (column B) i, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨l, Finset.mem_Iio.mp hl, rfl⟩

theorem project_column (i : Fin n) :
    project B i.val (column B i) = gramSchmidt ℝ (column B) i :=
  Submodule.eq_starProjection_of_mem_orthogonal (gramSchmidt_mem_orthogonal B i)
    ((flag B i.val).le_orthogonal_orthogonal (column_sub_gramSchmidt_mem B i))

/-- Exact vector identity for any integral triangular matrix with nonzero diagonal. -/
theorem triangular_gramSchmidt {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : ∀ r c, c < r → A r c = 0) (hd : ∀ i, A i i ≠ 0) (i : Fin n) :
    gramSchmidt ℝ (column (transform B A)) i =
      (A i i : ℝ) • gramSchmidt ℝ (column B) i := by
  rw [← project_column, project_congr _ B _ (triangular_flag B hA hd i.val),
    project_eq_of_sub_mem B (triangular_remainder B hA i), map_smul, project_column]

end General

variable {d m : ℕ} (B : (Fin (15*d+m) → ℝ) →ₗ[ℝ] E) (M : Maps (15*d) m) (j : ℕ)

theorem flag_transform (k : ℕ) : flag (transform B (T M j)) k = flag B k :=
  triangular_flag B (T_upper M j) (T_diag_ne_zero M j) k

theorem project_transform (k : ℕ) : project (transform B (T M j)) k = project B k :=
  project_congr _ B k (flag_transform B M j k)

/-- The off-diagonal shear contributes nothing to a Gram–Schmidt vector. -/
theorem gramSchmidt_transform (i : Fin (15*d+m)) :
    gramSchmidt ℝ (column (transform B (T M j))) i =
      (factor d j (order d m i) : ℝ) • gramSchmidt ℝ (column B) i := by
  rw [triangular_gramSchmidt B (T_upper M j) (T_diag_ne_zero M j), T_diag]

theorem gramSchmidt_left (i : Fin (15*d)) :
    gramSchmidt ℝ (column (transform B (T M j))) (i.castAdd m) =
      (2 : ℝ)^visits d j i • gramSchmidt ℝ (column B) (i.castAdd m) := by
  simp [gramSchmidt_transform, order, factor]

theorem gramSchmidt_right (k : Fin m) :
    gramSchmidt ℝ (column (transform B (T M j))) (k.natAdd (15*d)) =
      gramSchmidt ℝ (column B) (k.natAdd (15*d)) := by
  simp [gramSchmidt_transform, order, factor]

end CVPRelease.Shear
