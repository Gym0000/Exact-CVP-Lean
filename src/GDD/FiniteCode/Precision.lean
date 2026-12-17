module

public import GDD.Interface.BMPrecision.Real
public import GDD.FiniteCode.Perturbation
public import GDD.FiniteCode.Normal
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Explicit precision and failure budgets -/

public section

namespace GDD.FiniteCode

open scoped Real

theorem dyadicStep_pos (bits : ℕ) : 0 < dyadicStep bits := by
  unfold dyadicStep
  positivity

theorem dyadicStep_antitone : Antitone dyadicStep := by
  intro a b h
  unfold dyadicStep
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)

private theorem le_pow_logBits {x : ℝ} (hx : 0 < x) : x ≤ (2 : ℝ) ^ logBits x := by
  rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (b := 2) (by norm_num) hx]
  exact Nat.le_ceil _

private theorem logBits_le {x : ℝ} (hx : 0 < x) {k : ℕ} (h : x ≤ (2 : ℝ) ^ k) :
    logBits x ≤ k := by
  exact Nat.ceil_le.mpr ((Real.logb_le_iff_le_rpow (b := 2) (by norm_num) hx).mpr
    (by rwa [Real.rpow_natCast]))

private theorem pow2_le_exp_nat (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using Real.add_one_le_exp 1
  calc
    _ ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) he _
    _ = _ := by rw [← Real.exp_nat_mul, mul_one]

private theorem exp_truncation_upper (L : ℕ) :
    Real.exp ((truncation L : ℝ) ^ 2 / 2) ≤ (2 : ℝ) ^ (4 * truncation L ^ 2) := by
  let T := truncation L
  have he : Real.exp 1 ≤ (4 : ℝ) := (Real.exp_one_lt_d9).le.trans (by norm_num)
  calc
    Real.exp ((T : ℝ) ^ 2 / 2) ≤ Real.exp (((T ^ 2 : ℕ) : ℝ) * 1) := by
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [sq_nonneg (T : ℝ)]
    _ = Real.exp 1 ^ (T ^ 2) := Real.exp_nat_mul _ _
    _ ≤ (4 : ℝ) ^ (T ^ 2) := pow_le_pow_left₀ (Real.exp_pos _).le he _
    _ ≤ _ := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← pow_mul]
      apply pow_le_pow_right₀ (by norm_num)
      dsimp only [T]
      omega

/-- These prefix lengths are sufficient for both the uniform guard and the
truncated inverse-CDF (with rounding) at the coordinate step. -/
theorem prefixBits_sufficient (d L : ℕ) :
    dyadicStep (prefixBits d L) ≤ dyadicStep L ∧
    dyadicStep (prefixBits d L) ≤
      (dyadicStep (coordinateBits d L) / 2) * normalDensityFloor (truncation L) := by
  refine ⟨dyadicStep_antitone (by unfold prefixBits; omega), ?_⟩
  let p := coordinateBits d L
  let T : ℝ := truncation L
  let N : ℝ := (2 : ℝ) ^ (4 * truncation L ^ 2)
  have hN : 0 < N := by dsimp [N]; positivity
  have hs : √(2 * Real.pi) ≤ 4 := by
    exact (Real.sqrt_le_left (by norm_num)).mpr (by linarith [Real.pi_le_four])
  have he : Real.exp (T ^ 2 / 2) ≤ N := exp_truncation_upper L
  have hN' : 2 * √(2 * Real.pi) * Real.exp (T ^ 2 / 2) ≤ N * 2 ^ (8 + L) := by
    calc
      _ ≤ 8 * N := by
        have h := mul_le_mul (show 2 * √(2 * Real.pi) ≤ 8 by linarith) he
          (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 8)
        exact h
      _ ≤ _ := by
        rw [mul_comm N]
        apply mul_le_mul_of_nonneg_right _ hN.le
        exact (show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num) ▸
          pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos : 0 < (2 : ℝ) ^ p := by positivity
  have hroot : 0 < √(2 * Real.pi) := by positivity
  change ((2 : ℝ) ^ prefixBits d L)⁻¹ ≤ ((2 : ℝ) ^ p)⁻¹ / 2 *
    (Real.exp (-(T ^ 2) / 2) / √(2 * Real.pi))
  rw [show -(T ^ 2) / 2 = -(T ^ 2 / 2) by ring, Real.exp_neg]
  have heq : ((2 : ℝ) ^ p)⁻¹ / 2 * ((Real.exp (T ^ 2 / 2))⁻¹ / √(2 * Real.pi)) =
      ((2 : ℝ) ^ p * (2 * √(2 * Real.pi) * Real.exp (T ^ 2 / 2)))⁻¹ := by
    field_simp
  rw [heq]
  apply inv_anti₀ (by positivity)
  calc
    _ ≤ (2 : ℝ) ^ p * (N * 2 ^ (8 + L)) := mul_le_mul_of_nonneg_left hN' hpos.le
    _ = _ := by
      unfold prefixBits
      dsimp only [N, p]
      simp only [pow_add, mul_assoc]

private theorem dyadicStep_le_quarter {L : ℕ} (hL : 8 ≤ L) :
    4 * dyadicStep L ≤ 1 := by
  have h := dyadicStep_antitone (show 2 ≤ L by omega)
  have h₂ : dyadicStep 2 = 1 / 4 := by norm_num [dyadicStep]
  rw [h₂] at h
  linarith

/-- The prescribed coordinate precision is small enough for QR guard passage
and for upper enclosures of each of the `m` additive scores. The shared
dimension bound `d` dominates the dimension `e` of an individual code. -/
theorem coordinateBits_sufficient {d e m L : ℕ} (he : e ≤ d) (hm : m ≤ e) (hdL : d ≤ L) :
    (2 * qrFactor e (normCap e L) (dyadicStep L)) ^ (e + 2) *
        ((e : ℝ) * dyadicStep (coordinateBits d L)) ≤ dyadicStep L ∧
    64 * (e : ℝ) * (m : ℝ) *
      ((2 * qrFactor e (normCap e L) (dyadicStep L)) ^ (e + 2) *
        ((e : ℝ) * dyadicStep (coordinateBits d L))) ≤ dyadicStep L := by
  let A : ℝ := (2 : ℝ) ^ L
  let F := qrFactor e (normCap e L) (dyadicStep L)
  let P := coordinateBits d L
  have hA : 0 < A := by dsimp [A]; positivity
  have hA₁ : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hL' : (L : ℝ) ≤ A := by dsimp only [A]; exact_mod_cast L.lt_two_pow_self.le
  have heA : (e : ℝ) ≤ A := (by exact_mod_cast he.trans hdL : (e : ℝ) ≤ L).trans hL'
  have hmA : (m : ℝ) ≤ A := (by exact_mod_cast hm : (m : ℝ) ≤ e).trans heA
  have hT : (truncation L : ℝ) ≤ 4 * A := by
    simp only [truncation, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hK : normCap e L ≤ 8 * A ^ 2 := by
    unfold normCap
    calc
      _ ≤ 2 * A * (4 * A) := by gcongr
      _ = _ := by ring
  have hF₀ : 0 ≤ F := by dsimp [F, qrFactor, normCap, dyadicStep]; positivity
  have hK₀ : 0 ≤ normCap e L := by unfold normCap; positivity
  have hbase : 2 * F ≤ (2 : ℝ) ^ (10 + 4 * L) := by
    have hA₂ : 1 ≤ A ^ 2 := one_le_pow₀ hA₁
    have hK' : 1 + normCap e L ≤ 9 * A ^ 2 := by linarith
    have hf : 2 * F = 64 * (e : ℝ) * (1 + normCap e L) * A := by
      dsimp [F, qrFactor, dyadicStep, A]
      rw [div_inv_eq_mul]
      ring
    rw [hf]
    calc
      _ ≤ 64 * A * (9 * A ^ 2) * A := by gcongr
      _ ≤ 1024 * A ^ 4 := by nlinarith [show 0 ≤ A ^ 4 by positivity]
      _ = _ := by
        rw [pow_add, show (1024 : ℝ) = 2 ^ (10 : ℕ) by norm_num]
        dsimp only [A]
        rw [← pow_mul, Nat.mul_comm L 4]
  have hpow : (2 * F) ^ (e + 2) ≤ (2 : ℝ) ^ ((d + 2) * (10 + 4 * L)) := by
    calc
      _ ≤ ((2 : ℝ) ^ (10 + 4 * L)) ^ (e + 2) := pow_le_pow_left₀ (by positivity) hbase _
      _ ≤ ((2 : ℝ) ^ (10 + 4 * L)) ^ (d + 2) :=
        pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.add_le_add_right he 2)
      _ = _ := by rw [← pow_mul, Nat.mul_comm (10 + 4 * L)]
  let Q : ℝ := (2 : ℝ) ^ ((d + 2) * (10 + 4 * L))
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hP : (2 : ℝ) ^ P = Q * (256 * A ^ 4) := by
    dsimp only [P, coordinateBits, Q, A]
    rw [pow_add, pow_add, ← pow_mul, Nat.mul_comm L 4]
    norm_num
  let v : ℝ := (2 * F) ^ (e + 2) * ((e : ℝ) * dyadicStep P)
  have hv : v ≤ (256 * A ^ 3)⁻¹ := by
    have hdys : 0 ≤ dyadicStep P := (dyadicStep_pos _).le
    calc
      v ≤ Q * (A * dyadicStep P) := by
        dsimp only [v]
        gcongr
      _ = _ := by
        rw [dyadicStep, hP]
        field_simp
      _ = _ := rfl
  have hz : dyadicStep L = A⁻¹ := rfl
  change v ≤ dyadicStep L ∧ 64 * (e : ℝ) * (m : ℝ) * v ≤ dyadicStep L
  rw [hz]
  refine ⟨hv.trans ?_, ?_⟩
  · apply inv_anti₀ hA
    have h₁ : A ≤ A ^ 3 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hA₁ (by decide : 1 ≤ 3))
    linarith [show 0 ≤ A ^ 3 by positivity]
  · calc
      _ ≤ 64 * A * A * (256 * A ^ 3)⁻¹ := by
        have hv₀ : 0 ≤ v := mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) hF₀) _)
          (mul_nonneg (Nat.cast_nonneg _) (dyadicStep_pos _).le)
        gcongr
      _ ≤ A⁻¹ := by
        calc
          _ = 1 / (4 * A) := by field_simp; ring
          _ ≤ _ := by rw [one_div]; exact inv_anti₀ hA (by linarith)

/-- The dyadic scale pays for every scalar loss and every spherical band,
using only the two total caps and a maximum dimension. -/
theorem precision_failure_budget {δ : ℝ} (hδ : 0 < δ) {d D U : ℕ} (hd : 1 ≤ d) :
    let L := precisionScale δ d D U
    4 * dyadicStep L ≤ 1 ∧
    (D : ℝ) * (4 * dyadicStep L + 2 * Real.exp (-(truncation L : ℝ) ^ 2 / 2) +
      4 * dyadicStep L) + (U : ℝ) * (2 * √(d : ℝ) * dyadicStep L) ≤ δ := by
  intro L
  let A : ℝ := (2 : ℝ) ^ L
  have ha : 0 < A := by dsimp [A]; positivity
  have hL : 8 ≤ L := by dsimp [L, precisionScale]; omega
  have hF : Real.exp (-(truncation L : ℝ) ^ 2 / 2) ≤ dyadicStep L := by
    rw [show -(truncation L : ℝ) ^ 2 / 2 = -((truncation L : ℝ) ^ 2 / 2) by ring,
      Real.exp_neg, dyadicStep]
    apply inv_anti₀ ha
    refine (pow2_le_exp_nat L).trans (Real.exp_le_exp.mpr ?_)
    simp only [truncation, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [Nat.cast_nonneg (α := ℝ) L, sq_nonneg (L : ℝ)]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : √(d : ℝ) ≤ d := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) d)
    nlinarith only [hh]
  let M : ℝ := (d : ℝ) * ((D : ℝ) + 1) * ((U : ℝ) + 2)
  have hb : 256 * M * (1 / δ) ≤ A := by
    have h₁ : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast d.lt_two_pow_self.le
    have h₂ := le_pow_logBits (show 0 < (D : ℝ) + 1 by positivity)
    have h₃ := le_pow_logBits (show 0 < (U : ℝ) + 2 by positivity)
    have h₄ := le_pow_logBits (show 0 < 1 / δ by positivity)
    calc
      _ ≤ 256 * ((2 : ℝ) ^ d * 2 ^ logBits ((D : ℝ) + 1) * 2 ^ logBits ((U : ℝ) + 2)) *
          2 ^ logBits (1 / δ) := by dsimp only [M]; gcongr
      _ = A := by
        dsimp only [A, L, precisionScale]
        simp only [pow_add]
        norm_num
        ring
  have hMD : (D : ℝ) ≤ M := by
    dsimp only [M]
    calc
      (D : ℝ) ≤ (1 : ℝ) * ((D : ℝ) + 1) * 1 := by linarith
      _ ≤ _ := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) U]
  have hMU : (U : ℝ) * d ≤ M := by
    dsimp only [M]
    calc
      (U : ℝ) * d ≤ (d : ℝ) * ((U : ℝ) + 2) := by rw [mul_comm (U : ℝ)]; gcongr; linarith
      _ ≤ _ := by
        conv_lhs => rw [← mul_one (d : ℝ)]
        gcongr
        linarith [Nat.cast_nonneg (α := ℝ) D]
  have hδM : 256 * M * dyadicStep L ≤ δ := by
    change 256 * M * A⁻¹ ≤ δ
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ ha).mpr
    have hdiv : 256 * M / δ ≤ A := by rwa [← mul_one_div]
    have h := (div_le_iff₀ hδ).mp hdiv
    linarith
  refine ⟨dyadicStep_le_quarter hL, ?_⟩
  have hz := (dyadicStep_pos L).le
  calc
    _ ≤ (D : ℝ) * (10 * dyadicStep L) + (U : ℝ) * (2 * (d : ℝ) * dyadicStep L) := by
      gcongr
      linarith
    _ ≤ (10 * M + 2 * M) * dyadicStep L := by
      have h₁ := mul_le_mul_of_nonneg_right hMD hz
      have h₂ := mul_le_mul_of_nonneg_right hMU hz
      nlinarith only [h₁, h₂]
    _ ≤ 256 * M * dyadicStep L := by
      have hM : 0 ≤ M := by dsimp [M]; positivity
      gcongr
      linarith
    _ ≤ δ := hδM

/-- The `D` cap for positive nonempty calls is bounded by a polynomial in
the maximum dimension times the incidence cap. Under that bound the
two bit budgets are bounded by explicit polynomials in the maximum
dimension and the ceilings of the two stated base-two logarithms. -/
theorem bit_budgets_polynomial (δ : ℝ) {d D U : ℕ}
    (hD : D + 1 ≤ (d + 2) ^ 2 * (U + 2)) :
    let L := precisionScale δ d D U
    let Lmax := 10 + 3 * d + logBits (1 / δ) + 2 * logBits ((U : ℝ) + 2)
    coordinateBits d L ≤ coordinateBits d Lmax ∧ prefixBits d L ≤ prefixBits d Lmax := by
  intro L Lmax
  have hd : (d : ℝ) + 2 ≤ (2 : ℝ) ^ (d + 1) := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := d + 1)))
  have hU := le_pow_logBits (show 0 < (U : ℝ) + 2 by positivity)
  have hx : (D : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * (d + 1) + logBits ((U : ℝ) + 2)) := by
    calc
      _ ≤ ((d : ℝ) + 2) ^ 2 * ((U : ℝ) + 2) := by exact_mod_cast hD
      _ ≤ ((2 : ℝ) ^ (d + 1)) ^ 2 * 2 ^ logBits ((U : ℝ) + 2) := by gcongr
      _ = _ := by rw [← pow_mul, pow_add, Nat.mul_comm (d + 1) 2]
  have hL : L ≤ Lmax := by
    have h := logBits_le (by positivity) hx
    dsimp only [L, Lmax, precisionScale]
    omega
  have hp : coordinateBits d L ≤ coordinateBits d Lmax := by
    unfold coordinateBits
    gcongr
  refine ⟨hp, ?_⟩
  unfold prefixBits truncation
  gcongr

end GDD.FiniteCode
