import ExactCVP.ReleaseProjectionBitsClear
import CVPBase.Lattice.ProjectedColumns

/-!
# A bordered Gram determinant for projected data

For two vectors `u` and `v`, append `u` on the left and `v` on the right
of the Gram pairing. The last Schur complement is the dot product of `u`
with the residual of `v`. No independence hypothesis on either vector
is needed.
-/

namespace CVPRelease.ProjectionBits

open Spec Spine CVPBase
open scoped Matrix

variable {m k b : ℕ} {d : ℚ} {C : Basis m k} {u v : Fin m → ℚ}

/-- Pair the columns of `[C | u]` with the columns of `[C | v]`. -/
def borderedGram (C : Basis m k) (u v : Fin m → ℚ) :
    Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℚ :=
  fun i j => RationalChart.Exact.dot
    (Sum.elim (fun a r => C r a) (fun _ => u) i)
    (Sum.elim (fun a r => C r a) (fun _ => v) j)

theorem borderedGram_eq (C : Basis m k) (u v : Fin m → ℚ) :
    borderedGram C u v =
      Matrix.fromBlocks (Cᵀ * C) (Matrix.replicateCol (Fin 1) (Cᵀ *ᵥ v))
        (Matrix.replicateRow (Fin 1) (u ᵥ* C)) (Matrix.of fun _ _ => u ⬝ᵥ v) := by
  ext i j
  rw [borderedGram, RationalChart.Exact.dot_eq]
  cases i <;> cases j <;> rfl

/-- The bordered determinant gives the residual pairing, including the
case where `v` is outside the column span or the numerator vanishes. -/
theorem det_borderedGram (hc : LinearIndependent ℚ C.col) (u v : Fin m → ℚ) :
    (borderedGram C u v).det =
      (Cᵀ * C).det * (u ⬝ᵥ projectAway (rationalSpan (columnLattice C)) v) := by
  let : Invertible (Cᵀ * C) := Matrix.invertibleOfIsUnitDet _
    (isUnit_iff_ne_zero.mpr (gram_det_ne_zero_iff.mpr hc))
  rw [borderedGram_eq, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    Matrix.det_fin_one, projectAway_columnLattice hc, dotProduct_sub,
    Matrix.dotProduct_mulVec, Matrix.mul_assoc]
  rfl

/-- Increasing the order or the entry budget preserves the determinant bound. -/
theorem detBits_mono {n c : ℕ} (hk : k ≤ n) (hb : b ≤ c) : detBits k b ≤ detBits n c :=
  Nat.add_le_add (Nat.mul_le_mul hk hk) (Nat.mul_le_mul hk hb)

/-- All four blocks have a common squared scale and the same entry bound. -/
theorem cleared_borderedGram (hC : ∀ i j, Cleared d b (C i j))
    (hu : ∀ i, Cleared d b (u i)) (hv : ∀ i, Cleared d b (v i)) :
    Cleared ((d * d) ^ (k + 1)) (detBits (k + 1) (m + (b + b)))
      (borderedGram C u v).det := by
  rw [← Matrix.det_reindex_self finSumFinEquiv]
  have entries (i j : Fin k ⊕ Fin 1) :
      Cleared (d * d) (m + (b + b)) (borderedGram C u v i j) := by
    rw [borderedGram_eq]
    rcases i with i | i <;> rcases j with j | j
    · exact Cleared.dot (fun r => hC r i) (fun r => hC r j)
    · exact Cleared.dot (fun r => hC r i) hv
    · exact Cleared.dot hu (fun r => hC r j)
    · exact Cleared.dot hu hv
  exact Cleared.det fun i j => entries (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

/-- Pad the Gram determinant by a single factor of one, so its clearing
scale agrees exactly with that of the bordered determinant. -/
theorem cleared_gram (hC : ∀ i j, Cleared d b (C i j)) (h1 : Cleared d b 1) :
    Cleared ((d * d) ^ (k + 1)) (detBits (k + 1) (m + (b + b))) (Cᵀ * C).det := by
  have hG : Cleared ((d * d) ^ k) (detBits k (m + (b + b))) (Cᵀ * C).det :=
    Cleared.det fun i j => Cleared.dot (fun r => hC r i) (fun r => hC r j)
  have h := hG.mul (h1.mul h1)
  rw [mul_one, mul_one, ← pow_succ] at h
  apply h.mono
  unfold detBits
  rw [Nat.succ_mul k (m + (b + b)), Nat.add_assoc (k * k)]
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.le_succ k) (Nat.le_succ k))
    (Nat.add_le_add_left (Nat.le_add_left _ _) _)

/-- A single determinant quotient controls a general residual pairing. -/
theorem projectAway_dot_fits (hc : LinearIndependent ℚ C.col)
    (hd : d ≠ 0) (h1 : Cleared d b 1) (hC : ∀ i j, Cleared d b (C i j))
    (hu : ∀ i, Cleared d b (u i)) (hv : ∀ i, Cleared d b (v i)) :
    Fits (detBits (k + 1) (m + (b + b)) + 1)
      (u ⬝ᵥ projectAway (rationalSpan (columnLattice C)) v) := by
  have h := cleared_borderedGram hC hu hv
  rw [det_borderedGram hc] at h
  exact fits_of_cleared (pow_ne_zero _ (mul_ne_zero hd hd))
    (gram_det_ne_zero_iff.mpr hc) h (cleared_gram hC h1)

end CVPRelease.ProjectionBits
