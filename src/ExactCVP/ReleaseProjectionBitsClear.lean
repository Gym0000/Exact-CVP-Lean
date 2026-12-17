import ExactCVP.ReleaseRationalChart
import ExactCVP.ReleaseShortBits
import ExactCVP.ReleaseSpineBits

/-!
# Bounds after clearing a common denominator

The scale is shared across every term in a sum and raised to the matrix
order in a determinant. It need not be the least common denominator.
-/

namespace CVPRelease.ProjectionBits

open Spec Spine RationalChart
open scoped Matrix

/-- Multiplication by `d` produces an integer of magnitude at most `2 ^ b`. -/
def Cleared (d : ℚ) (b : ℕ) (x : ℚ) : Prop :=
  let q := Exact.mul d x
  q.den = 1 ∧ q.num.natAbs ≤ Nat.pow 2 b

variable {m n b c : ℕ} {d e x y : ℚ}

/-- An integer witness is equivalent to the test on the two reduced fields. -/
theorem cleared_iff : Cleared d b x ↔ ∃ z : ℤ, (z : ℚ) = d * x ∧ |(z : ℚ)| ≤ 2 ^ b := by
  simp only [Cleared, Exact.mul_eq]
  constructor
  · rintro ⟨h, hb⟩
    refine ⟨(d * x).num, ?_, ?_⟩
    · simpa only [h, Nat.cast_one, mul_one] using (Rat.mul_den_eq_num (d * x)).symm
    · rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hb
  · rintro ⟨z, hz, hb⟩
    rw [← hz, Rat.den_intCast, Rat.num_intCast]
    rw [← Int.cast_abs, ← Int.natCast_natAbs] at hb
    exact ⟨rfl, by exact_mod_cast hb⟩

theorem Cleared.mono (hx : Cleared d b x) (h : b ≤ c) : Cleared d c x := by
  exact ⟨hx.1, hx.2.trans (Nat.pow_le_pow_right (by decide) h)⟩

theorem Cleared.mul (hx : Cleared d b x) (hy : Cleared e c y) :
    Cleared (d * e) (b + c) (x * y) := by
  obtain ⟨u, hu, hb⟩ := cleared_iff.mp hx
  obtain ⟨v, hv, hc⟩ := cleared_iff.mp hy
  apply cleared_iff.mpr
  refine ⟨u * v, ?_, ?_⟩
  · rw [Int.cast_mul, hu, hv, mul_mul_mul_comm]
  · rw [Int.cast_mul, abs_mul, pow_add]
    exact mul_le_mul hb hc (abs_nonneg _) (by positivity)

/-- A common scale for all terms charges the number of summands only once. -/
theorem Cleared.sum {f : Fin m → ℚ} (hf : ∀ i, Cleared d b (f i)) :
    Cleared d (m + b) (∑ i, f i) := by
  choose z hz hb using fun i => cleared_iff.mp (hf i)
  apply cleared_iff.mpr
  refine ⟨∑ i, z i, ?_, ?_⟩
  · rw [Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hz i
  · rw [Int.cast_sum, pow_add]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin m, (2 : ℚ) ^ b := Finset.sum_le_sum fun i _ => hb i
      _ = (m : ℚ) * 2 ^ b := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le)
        (by positivity)

theorem Cleared.dot {u v : Fin m → ℚ} (hu : ∀ i, Cleared d b (u i))
    (hv : ∀ i, Cleared e c (v i)) :
    Cleared (d * e) (m + (b + c)) (u ⬝ᵥ v) :=
  Cleared.sum fun i => (hu i).mul (hv i)

/-- An integer magnitude estimate with one spare bit gives a strict bound. -/
private theorem natAbs_lt {z : ℤ} (h : |(z : ℚ)| ≤ 2 ^ b) : z.natAbs < 2 ^ (b + 1) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs] at h
  have hz : z.natAbs ≤ 2 ^ b := by exact_mod_cast h
  exact hz.trans_lt (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _))

/-- Cancel the shared scale, then pass to the canonical reduced numerator
and denominator. The numerator may be zero and either integer may be negative. -/
theorem fits_of_cleared (hd : d ≠ 0) (hy : y ≠ 0)
    (hnum : Cleared d b (y * x)) (hden : Cleared d b y) : Fits (b + 1) x := by
  obtain ⟨u, hu, hb⟩ := cleared_iff.mp hnum
  obtain ⟨v, hv, hc⟩ := cleared_iff.mp hden
  have hvq : (v : ℚ) ≠ 0 := hv.symm ▸ mul_ne_zero hd hy
  have hvz : v ≠ 0 := by exact_mod_cast hvq
  have he : x = Rat.divInt u v := by
    rw [Rat.divInt_eq_div, eq_div_iff hvq, hu, hv, mul_comm x, mul_assoc]
  obtain ⟨a, h₁, h₂⟩ := Rat.num_den_mk hvz he
  have ha : 0 < a.natAbs := Int.natAbs_pos.mpr (fun h => hvz (by rw [h₂, h, zero_mul]))
  have hnu := natAbs_lt hb
  have hdv := natAbs_lt hc
  rw [h₁, Int.natAbs_mul] at hnu
  rw [h₂, Int.natAbs_mul, Int.natAbs_natCast] at hdv
  exact ⟨(Nat.le_mul_of_pos_left _ ha).trans_lt hnu, (Nat.le_mul_of_pos_left _ ha).trans_lt hdv⟩

/-- Uniform determinant exponent. The square absorbs the permutation count. -/
def detBits (n b : ℕ) : ℕ := n * n + n * b

/-- The determinant of the cleared integer matrix witnesses integrality.
The empty determinant is included. -/
theorem Cleared.det {A : Basis n n} (h : ∀ i j, Cleared d b (A i j)) :
    Cleared (d ^ n) (detBits n b) A.det := by
  choose z hz hb using fun i j => cleared_iff.mp (h i j)
  let Z : Matrix (Fin n) (Fin n) ℤ := Matrix.of z
  have hZ : (Z.map (Int.cast : ℤ → ℚ)) = d • A := by
    ext i j
    exact hz i j
  refine cleared_iff.mpr ⟨Z.det, ?_, ?_⟩
  · rw [Int.cast_det, hZ, Matrix.det_smul, Fintype.card_fin]
  · rw [Int.cast_det]
    refine (ShortBits.det_le_columns _ (fun _ => b) (fun i j => hb i j)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, detBits,
      pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ShortBits.factorial_le_dyadic n)
      (by positivity)

end CVPRelease.ProjectionBits
