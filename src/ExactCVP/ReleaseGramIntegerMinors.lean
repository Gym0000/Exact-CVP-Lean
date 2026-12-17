import ExactCVP.ReleaseGramCore

/-!
# Integral witnesses for scaled residuals

The determinant of the integer prefix Gram matrix casts to the rational
prefix determinant. A bordered integer matrix gives an integral witness for
each projected coordinate, even for a vector outside the column span.
-/

namespace CVPRelease.GramInteger

open GramCore CVPBase RationalChart ProjectionBits
open scoped Matrix

variable {m n k : ℕ} (A : Data m n)

/-- The first `k` input columns as a rectangular integer matrix. -/
def prefixCols (hk : k ≤ n) : Matrix (Fin m) (Fin k) ℤ :=
  fun r j => A (j.castLE hk) r

/-- Pair the columns of the prefix extended by `u` and by `x`, respectively. -/
def border (hk : k ≤ n) (u x : Column m) :
    Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℤ :=
  fun i j => dot (Sum.elim (fun a => A (a.castLE hk)) (fun _ => u) i)
    (Sum.elim (fun a => A (a.castLE hk)) (fun _ => x) j)

theorem cast_apply (x : Column m) (r : Fin m) :
    (x r : ℚ) = GramCore.cast x r := by rw [GramCore.cast_eq]

theorem cast_injective : Function.Injective (GramCore.cast (m := m)) := by
  intro x y h
  funext r
  exact Int.cast_injective (α := ℚ) (by rw [cast_apply, cast_apply, h])

/-- Cast the integer determinant without any rank condition. -/
theorem cast_prefix_det (hk : k ≤ n) :
    (((prefixCols A hk)ᵀ * prefixCols A hk).det : ℚ) = prefixGramDet (basis A) k hk := by
  rw [Int.cast_det, prefixGramDet]
  congr 1
  ext i j
  change ((∑ r, A (i.castLE hk) r * A (j.castLE hk) r : ℤ) : ℚ) =
    (GramCore.cast (A (i.castLE hk))) ⬝ᵥ GramCore.cast (A (j.castLE hk))
  rw [← dot_eq, cast_dot]

theorem prefix_det_zero :
    ((prefixCols A (Nat.zero_le n))ᵀ * prefixCols A (Nat.zero_le n)).det = 1 :=
  Matrix.det_isEmpty

theorem cast_border_det (hk : k ≤ n) (u x : Column m) :
    ((border A hk u x).det : ℚ) =
      (borderedGram (prefixMatrix (basis A) k hk) (GramCore.cast u) (GramCore.cast x)).det := by
  rw [Int.cast_det]
  congr 1
  ext i j
  rw [Matrix.map_apply, border, cast_dot, borderedGram, Exact.dot_eq]
  cases i <;> cases j <;> rfl

variable {A} (hA : LinearIndependent ℚ (basis A).col)
include hA

theorem prefix_pos (hk : k ≤ n) : 0 < prefixGramDet (basis A) k hk :=
  gram_det_pos_iff.mpr (linearIndependent_prefixMatrix hA hk)

theorem prefix_det_pos (hk : k ≤ n) :
    0 < ((prefixCols A hk)ᵀ * prefixCols A hk).det := by
  have h := prefix_pos hA hk
  rw [← cast_prefix_det] at h
  exact_mod_cast h

/-- A mixed minor represents the pairing with an arbitrary integral vector. -/
theorem border_det_eq (hk : k ≤ n) (u x : Column m) :
    ((border A hk u x).det : ℚ) =
      prefixGramDet (basis A) k hk *
        (GramCore.cast u ⬝ᵥ projectOff (basis A) k (GramCore.cast x)) := by
  rw [cast_border_det, det_borderedGram (linearIndependent_prefixMatrix hA hk),
    columnLattice_prefixMatrix, projectOff_eq, prefixGramDet]

/-- A unit row extracts a single coordinate of the scaled residual. -/
theorem border_unit (hk : k ≤ n) (x : Column m) (r : Fin m) :
    ((border A hk (Pi.single r 1) x).det : ℚ) =
      prefixGramDet (basis A) k hk * projectOff (basis A) k (GramCore.cast x) r := by
  have hu : GramCore.cast (Pi.single r 1) = Pi.single r 1 := by
    funext a
    by_cases h : a = r
    · simp [GramCore.cast_eq, h]
    · simp [GramCore.cast_eq, Pi.single_eq_of_ne h]
  rw [border_det_eq hA, hu, single_one_dotProduct]

/-- The whole scaled residual admits a simultaneous integer witness. -/
theorem exists_scaled (hk : k ≤ n) (x : Column m) :
    ∃ z : Column m, GramCore.cast z =
      prefixGramDet (basis A) k hk • projectOff (basis A) k (GramCore.cast x) := by
  refine ⟨fun r => (border A hk (Pi.single r 1) x).det, ?_⟩
  funext r
  rw [← cast_apply, Pi.smul_apply, smul_eq_mul]
  exact border_unit hA hk x r

end CVPRelease.GramInteger
