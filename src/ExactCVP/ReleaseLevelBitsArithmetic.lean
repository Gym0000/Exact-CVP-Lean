import ExactCVP.ReleaseCenterBits
import ExactCVP.ReleaseProjectionBits
import ExactCVP.ReleaseRowGrowth
import ExactCVP.ReleaseRationalReader

/-!
# Rational bit bounds for one binary level

A row of the basis needs just one denominator for its product with the
integer shear. For a rational dot product we clear the two vectors
separately. In both cases the number of terms is charged once.
-/

namespace CVPRelease.LevelBits

open Spine ProjectionBits RationalChart CVP.BinaryFiber
open scoped Matrix

variable {p n d m a b W : ℕ}

/-- One common denominator for a vector, including a witness for the
scale itself. The empty product gives scale one. -/
theorem vector_scale {u : Fin n → ℚ} (hu : ∀ i, Fits a (u i)) :
    ∃ D : ℚ, D ≠ 0 ∧ Cleared D (n * a + a) 1 ∧
      ∀ i, Cleared D (n * a + a) (u i) := by
  let D := ∏ i, (u i).den
  have hd : D ≤ 2 ^ (n * a) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using CenterBits.subprod_le hu Finset.univ
  have hp : 0 < D := Finset.prod_pos fun _ _ => Rat.den_pos _
  refine ⟨D, Nat.cast_ne_zero.mpr hp.ne', ?_, fun i => cleared_of_fits hd (hu i)
    (Finset.dvd_prod_of_mem (fun j => (u j).den) (Finset.mem_univ i))⟩
  refine cleared_iff.mpr ⟨D, by rw [Int.cast_natCast, mul_one], ?_⟩
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast hd.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ a))

/-- The denominator is the product of the two scales. Clearing the
whole sum before reduction also covers cancellation to zero. -/
theorem dot_of_cleared {u v : Fin n → ℚ} {D E : ℚ}
    (hd : D ≠ 0) (he : E ≠ 0) (hd₁ : Cleared D a 1) (he₁ : Cleared E b 1)
    (hu : ∀ i, Cleared D a (u i)) (hv : ∀ i, Cleared E b (v i)) :
    Fits (n + (a + b) + 1) (u ⬝ᵥ v) := by
  apply fits_of_cleared (mul_ne_zero hd he) (one_ne_zero : (1 : ℚ) ≠ 0)
  · rw [one_mul]
    exact Cleared.dot hu hv
  · have h := hd₁.mul he₁
    rw [one_mul] at h
    exact h.mono (Nat.le_add_left ..)

/-- Reduced dot product budget for independently bounded rational vectors. -/
def dotBits (n a b : ℕ) : ℕ := n + ((n * a + a) + (n * b + b)) + 1

theorem dot_fits {u v : Fin n → ℚ} (hu : ∀ i, Fits a (u i)) (hv : ∀ i, Fits b (v i)) :
    Fits (dotBits n a b) (u ⬝ᵥ v) := by
  obtain ⟨D, hd, hd₁, hD⟩ := vector_scale hu
  obtain ⟨E, he, he₁, hE⟩ := vector_scale hv
  exact dot_of_cleared hd he hd₁ he₁ hD hE

/-- Before reduction, each cross product has at most the sum of the
two input widths. The divisor may have either sign. -/
theorem div_fits {x y : ℚ} (hx : Fits a x) (hy : Fits b y) (hne : y ≠ 0) :
    Fits (a + b) (x / y) := by
  have hd : (x.den : ℤ) * y.num ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.mpr x.den_pos.ne') (Rat.num_ne_zero.mpr hne)
  apply CenterBits.fits_iff.mpr
  refine ScalarBounds.ratBits_fraction (n := x.num * (y.den : ℤ)) hd ?_ ?_ ?_
  · rw [Rat.div_def', Rat.divInt_eq_div]
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact ScalarBounds.size_mul hx.size.1 hy.size.2
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact ScalarBounds.size_mul hx.size.2 hy.size.1

/-- The shear has integer entries, so its magnitude costs just `J` bits
in the cleared product. The final bit makes the bounds strict. -/
def entryBits (n W J : ℕ) : ℕ := n + (n * W + W + J) + 1

theorem le_entryBits (n W J : ℕ) : W ≤ entryBits n W J := by
  unfold entryBits
  omega

/-- A single bound for every key and every entry of the actual basis
change. No rank assumption is needed for this part. -/
theorem levelMatrix_fits {B : Spec.Basis p (15*d+m)} (hB : ∀ i j, Fits W (B i j))
    (M : Maps (15*d) m) (J : ℕ) (i : Fin p) (j : Fin (15*d+m)) :
    Fits (entryBits (15*d+m) W J) (levelMatrix B M J i j) := by
  obtain ⟨D, hd, hd₁, hD⟩ := vector_scale (hB i)
  have he₁ : Cleared 1 J 1 := by
    exact cleared_iff.mpr ⟨1, by simp, by simpa using (one_le_pow₀ (n := J) (by norm_num : (1:ℚ) ≤ 2))⟩
  have hT (l : Fin (15*d+m)) : Cleared 1 J (Shear.T M J l j : ℚ) :=
    cleared_iff.mpr ⟨Shear.T M J l j, (one_mul _).symm, RowGrowth.entry M J l j⟩
  rw [levelMatrix_eq, Matrix.mul_apply]
  exact dot_of_cleared hd one_ne_zero hd₁ he₁ hD hT

end CVPRelease.LevelBits
