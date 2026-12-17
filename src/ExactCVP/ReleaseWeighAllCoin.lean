import ExactCVP.ReleaseWeighAllRow

/-!
# Invariance of the exact integer threshold

Cancellation of a common factor must preserve even a rounding tie. The strict
lower endpoint and inclusive upper endpoint of the rounding interval imply
uniqueness of its grid point. Both branches then depend only on the quotient.
-/

namespace CVPRelease.WeighAll

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits ratBits_le)
open IntegerTable (build rowText rowWrites RowInputs coinWidth)
open Suffix (minimum lookup)

open Series

private theorem grid_le {a c : ℕ} {s : ℝ} {b : ℕ}
    (hu : (a : ℝ) / 2^b - s ≤ (1/2 : ℝ)^(b+1))
    (hl : -(1/2 : ℝ)^(b+1) < (c : ℝ) / 2^b - s) : a ≤ c := by
  have h : ((a : ℝ) - c) / 2^b < 1 / 2^b := by
    rw [sub_div]
    rw [pow_succ, div_pow, one_pow] at hu hl
    linarith only [hu, hl]
  have h' := (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2^b)).mp h
  have h'' : (a : ℝ) < (c : ℝ) + 1 := by linarith only [h']
  exact Nat.le_of_lt_succ (by exact_mod_cast h'')

private theorem round_eq {a c : ExpSum} (b : ℕ)
    (ad : 0 < a.den) (an : 0 < a.num) (cd : 0 < c.den) (cn : 0 < c.num)
    (eq : (a.num : ℝ)/a.den = (c.num : ℝ)/c.den) :
    Series.round b a = Series.round b c := by
  have left := Expansion.round_error_interval b ad an
  have right := Expansion.round_error_interval b cd cn
  have same := congrArg (fun x : ℝ => x⁻¹) eq
  simp only [inv_div] at same
  rw [same] at left
  exact le_antisymm (grid_le left.2 right.1) (grid_le right.2 left.1)

/-- Exact invariance of the series coin for two nonnegative representations,
with no bound on the common factors and no strictness assumption at cutoff. -/
theorem coin_eq (b : ℕ) {x y z r : ℤ} (hx : 0 ≤ x) (hy : 0 < y)
    (hz : 0 ≤ z) (hr : 0 < r) (eq : (x : ℚ) / y = (z : ℚ) / r) :
    Series.coin b x y = Series.coin b z r := by
  have off : Int.ofNat b * y ≤ x ↔ Int.ofNat b * r ≤ z := by
    have cut : (b : ℚ) * y ≤ x ↔ (b : ℚ) * r ≤ z := by
      rw [← le_div_iff₀ (by positivity), ← le_div_iff₀ (by positivity), eq]
    exact_mod_cast cut
  simp only [Series.coin, off]
  split
  · rfl
  · let p := piRatio (precision b)
    have spec : AtanProof.PiRatioSpec (precision b) p.1 p.2 := AtanProof.piRatio_spec _
    have A := Expansion.partialSum_invariant (mul_nonneg hx spec.num_pos.le)
      (mul_pos hy spec.den_pos) (terms b)
    have B := Expansion.partialSum_invariant (mul_nonneg hz spec.num_pos.le)
      (mul_pos hr spec.den_pos) (terms b)
    apply round_eq b A.den_pos A.num_pos B.den_pos B.num_pos
    have he : (x : ℝ) / y = (z : ℝ) / r := by
      simpa using congrArg (fun u : ℚ => (u : ℝ)) eq
    have ratio : ((x*p.1 : ℤ) : ℝ) / (y*p.2 : ℤ) =
        ((z*p.1 : ℤ) : ℝ) / (r*p.2 : ℤ) := by
      rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_mul,
        ← div_mul_div_comm, ← div_mul_div_comm, he]
    rw [A.value, B.value, ratio]

#print axioms coin_eq

end CVPRelease.WeighAll
