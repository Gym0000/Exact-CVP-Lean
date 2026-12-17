import ExactCVP.ReleasePivotWhole

/-!
# Exact rational matrix update

The projected search uses the original row coordinates. The update is
performed on the unprojected matrix, including for rectangular inputs.
-/

namespace CVPRelease.Pivot

open CVP.FlagBasis RationalChart CVPBase CVPBase.Distance
open InnerProductSpace ShortRank

variable {m n : ℕ} (B : Spec.Basis m n) (j : ℕ) (z : Fin (n-j) → ℤ)

/-- Apply the integral pivot to a rational matrix in its original row space. -/
def update : Spec.Basis m n := Exact.change B (atColumn n j z)

theorem update_eq : update B j z = B * (atColumn n j z).map (Int.castRingHom ℚ) :=
  Exact.change_eq B _

theorem columnMap_update :
    columnMap (update B j z) = transform (columnMap B) (atColumn n j z) :=
  columnMap_change B _

/-- The matrix on the projected side is exactly the integer column change
of the previous image, entry for entry. -/
theorem image_update :
    Projector.image (update B j z) j = Exact.change (Projector.image B j) (pivot z) := by
  apply Matrix.ext_col
  intro i
  apply euclideanEmbedding_injective
  rw [← columnMap_column, ← columnMap_column, Projector.columnMap_image, columnMap_update,
    suffix_atColumn, columnMap_change, Projector.columnMap_image]

theorem update_before (i : Fin n) (hi : i.val < j) :
    (update B j z).col i = B.col i := by
  apply euclideanEmbedding_injective
  rw [← columnMap_column, ← columnMap_column, columnMap_update, atColumn,
    column_embed_before _ _ i hi]

theorem squares_outside (i : Fin n) (hi : i.val < j ∨ j + active z ≤ i.val) :
    Projector.squares (update B j z) i = Projector.squares B i := by
  have h := gs_outside (columnMap B) z ⊥ i hi
  simp only [GS.gs_bot] at h
  apply Rat.cast_injective (α := ℝ)
  rw [Projector.cast_squares, Projector.cast_squares, columnMap_update, gsSquared, gsSquared, h]

/-- Purely rational input and output inequalities. Both shortness and the
updated GS bounds use squared lengths, with no square root in the test. -/
theorem squares_bound {q : ℚ}
    (short : squared (Projector.image B j) 0 z ≤ q)
    (hold : ∀ i, Projector.squares B i ≤ q) :
    ∀ i, Projector.squares (update B j z) i ≤ q := by
  rw [← Rat.cast_le (K := ℝ), Projector.cast_squared_zero, Projector.columnMap_image] at short
  have hq : 0 ≤ (q : ℝ) := (sq_nonneg _).trans short
  have old (i : Fin n) : ‖gramSchmidt ℝ (column (columnMap B)) i‖ ≤ Real.sqrt q := by
    have h := hold i
    rw [← Rat.cast_le (K := ℝ), Projector.cast_squares, gsSquared, real_inner_self_eq_norm_sq] at h
    exact Real.le_sqrt_of_sq_le h
  have bound := gramSchmidt_atColumn (columnMap B) z (Real.le_sqrt_of_sq_le short) old
  intro i
  rw [← Rat.cast_le (K := ℝ), Projector.cast_squares, columnMap_update, gsSquared,
    real_inner_self_eq_norm_sq, ← Real.le_sqrt (norm_nonneg _) hq]
  exact bound i

theorem update_independent (h : LinearIndependent ℚ B.col) :
    LinearIndependent ℚ (update B j z).col :=
  Tiny.change_independent h (update_eq B j z) (Int.isUnit_iff_abs_eq.mp (atColumn_unit z))

/-- The same integer change transports every closest coefficient vector,
including ties, back to the original rational input. -/
theorem nearest_update (t : Fin m → ℚ) (x : Fin n → ℤ) :
    Spec.Nearest B t (Tiny.push (atColumn n j z) x) ↔ Spec.Nearest (update B j z) t x :=
  Tiny.nearest_push_iff t (update_eq B j z) (Int.isUnit_iff_abs_eq.mp (atColumn_unit z)) x

#print axioms update
#print axioms columnMap_update
#print axioms image_update
#print axioms squares_outside
#print axioms squares_bound
#print axioms update_independent
#print axioms nearest_update

end CVPRelease.Pivot
