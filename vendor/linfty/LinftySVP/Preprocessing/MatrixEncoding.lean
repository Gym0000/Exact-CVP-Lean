module

public import LinftySVP.Preprocessing.BasisEncoding

@[expose] public section


/-!
# Exact preprocessing representations: MatrixEncoding

Mathematical proof adaptation from FasterSVP commit
`d8186b6ad658de94fc5fc63c4c8027f9c1525904`, A4ProgramMatrixBounds.lean
(excluding its old projectedAt wrapper).
Only the frozen rational encodings and mathematical definitions are imported.
The original program/library modules and their unverified implementation chains
are NOT imported. These are bit-length estimates, not runtime certificates.
-/

noncomputable section
namespace LinftySVP.Preprocessing

open FasterSVP.GDD26

variable {m d n : ℕ}

theorem encRat_inv_length (q : ℚ) : (encRat q⁻¹).length = (encRat q).length := by
  by_cases hq : q.num = 0
  · have he : q = 0 := Rat.num_eq_zero.mp hq
    simp [he]
  · simp only [Encoding.encRat_length, Rat.num_inv, Rat.den_inv, ite_eq_right hq,
      Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hq, Int.natAbs_natCast, one_mul]
    omega

theorem sum_den_dvd {α : Type*} (s : Finset α) (f : α → ℚ) (D : ℕ)
    (h : ∀ a ∈ s, (f a).den ∣ D) : (∑ a ∈ s, f a).den ∣ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (Rat.add_den_dvd_lcm _ _).trans
        (Nat.lcm_dvd (h a (Finset.mem_insert_self _ _))
          (ih (by intro b hb; exact h b (Finset.mem_insert_of_mem hb))))

theorem prod_den_dvd {α : Type*} (s : Finset α) (f : α → ℚ) :
    (∏ a ∈ s, f a).den ∣ ∏ a ∈ s, (f a).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul (dvd_refl _) ih)

theorem det_den_dvd_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (D : ℕ)
    (hD : ∀ i j, (A i j).den ∣ D) : A.det.den ∣ D ^ n := by
  rw [Matrix.det_apply']
  apply sum_den_dvd
  intro σ _
  apply (Rat.mul_den_dvd _ _).trans
  simp only [Rat.den_intCast, one_mul]
  apply (prod_den_dvd _ _).trans
  have he : (∏ _i : Fin n, D) = D ^ n := by simp
  rw [← he]
  exact Finset.prod_dvd_prod_of_dvd _ _ (by intro i _; exact hD (σ i) i)

theorem abs_det_le_two_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (b : ℕ)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ (2 : ℝ) ^ b) :
    |(A.det : ℝ)| ≤ (2 : ℝ) ^ (n * n + n * b) := by
  rw [Rat.cast_det, Matrix.det_apply']
  have hterm (σ : Equiv.Perm (Fin n)) :
      |((σ.sign : ℤ) : ℝ) * ∏ i, (A (σ i) i : ℝ)| ≤ ((2 : ℝ) ^ b) ^ n := by
    rw [abs_mul, abs_unit_intCast, one_mul, Finset.abs_prod]
    calc
      (∏ i : Fin n, |(A (σ i) i : ℝ)|) ≤ ∏ _i : Fin n, (2 : ℝ) ^ b :=
        Finset.prod_le_prod₀ (by intro i _; exact abs_nonneg _) (by intro i _; exact hA _ _)
      _ = _ := by simp
  have hfac : (n.factorial : ℝ) ≤ (2 : ℝ) ^ (n * n) := by
    have hn : n ≤ 2 ^ n := (Nat.lt_two_pow_self : n < 2 ^ n).le
    have h := (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left hn n)
    rw [← pow_mul] at h
    exact_mod_cast h
  calc
    |∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℝ) * ∏ i, (A (σ i) i : ℝ)|
        ≤ ∑ σ : Equiv.Perm (Fin n),
          |((σ.sign : ℤ) : ℝ) * ∏ i, (A (σ i) i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ((2 : ℝ) ^ b) ^ n :=
      Finset.sum_le_sum (by intro σ _; exact hterm σ)
    _ = n.factorial * ((2 : ℝ) ^ b) ^ n := by simp [Fintype.card_perm]
    _ ≤ (2 : ℝ) ^ (n * n) * ((2 : ℝ) ^ b) ^ n :=
      mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = (2 : ℝ) ^ (n * n + n * b) := by
      rw [pow_add, ← pow_mul, Nat.mul_comm b n]

theorem natSize_pow_le (D n : ℕ) : (D ^ n).size ≤ n * D.size + 1 := by
  apply Nat.size_le.mpr
  have hp := Nat.pow_le_pow_left (Nat.lt_size_self D).le n
  rw [← pow_mul, Nat.mul_comm D.size n] at hp
  exact hp.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem encRat_det_length_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (D b : ℕ)
    (hD : 0 < D) (hden : ∀ i j, (A i j).den ∣ D)
    (hmag : ∀ i j, |(A i j : ℝ)| ≤ (2 : ℝ) ^ b) :
    (encRat A.det).length ≤ 2 * (n * n + n * b) + 4 * (n * D.size + 1) + 3 := by
  have he := encRat_length_le_of_abs_le_pow A.det (D ^ n) (n * n + n * b)
    (pow_pos hD n) (det_den_dvd_pow A D hden) (abs_det_le_two_pow A b hmag)
  have hp := natSize_pow_le D n
  omega

theorem encRat_adjugate_length_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (D b : ℕ)
    (hD : 0 < D) (hden : ∀ i j, (A i j).den ∣ D)
    (hmag : ∀ i j, |(A i j : ℝ)| ≤ (2 : ℝ) ^ b) (i j : Fin n) :
    (encRat (A.adjugate i j)).length ≤
      2 * (n * n + n * b) + 4 * (n * D.size + 1) + 3 := by
  rw [Matrix.adjugate_apply]
  apply encRat_det_length_le _ D b hD
  · intro r c
    by_cases hr : r = j
    · subst r
      by_cases hc : c = i <;> simp [Matrix.updateRow_apply, hc]
    · simpa [Matrix.updateRow_apply, hr] using hden r c
  · intro r c
    by_cases hr : r = j
    · subst r
      by_cases hc : c = i
      · subst c
        simpa [Matrix.updateRow_apply] using (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) :
          (1 : ℝ) ≤ 2 ^ b)
      · simp [Matrix.updateRow_apply, hc, le_of_lt (pow_pos (by norm_num : (0 : ℝ) < 2) b)]
    · simpa [Matrix.updateRow_apply, hr] using hmag r c

theorem size_inv_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    size A⁻¹ ≤ 2 * (encNat n).length +
      n * n * (4 * (n * n + n * size A) + 8 * (n * (size A + 1) + 1) + 6) := by
  let D := denLcm A
  have hD : 0 < D := denLcm_pos A
  have hden : ∀ i j, (A i j).den ∣ D :=
    Matrix.den_dvd_iff.mp (dvd_refl A.den)
  have hmag : ∀ i j, |(A i j : ℝ)| ≤ (2 : ℝ) ^ size A :=
    fun i j => (abs_entry_lt_two_pow_size A i j).le
  have hdet := encRat_det_length_le A D (size A) hD hden hmag
  have hbits : D.size ≤ size A + 1 := Encoding.denLcm_size_le A
  have hentry (i j : Fin n) : (encRat (A⁻¹ i j)).length ≤
      4 * (n * n + n * size A) + 8 * (n * (size A + 1) + 1) + 6 := by
    have hadj := encRat_adjugate_length_le A D (size A) hD hden hmag i j
    have he : A⁻¹ i j = A.det⁻¹ * A.adjugate i j := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
      rfl
    rw [he]
    have hm := Encoding.encRat_mul_length_le A.det⁻¹ (A.adjugate i j)
    rw [encRat_inv_length] at hm
    have hmul := Nat.mul_le_mul_left n hbits
    omega
  rw [Encoding.size_eq_sum]
  calc
    (encNat n).length + (encNat n).length +
        ∑ i : Fin n, ∑ j : Fin n, (encRat (A⁻¹ i j)).length ≤
      2 * (encNat n).length + ∑ _i : Fin n, ∑ _j : Fin n,
        (4 * (n * n + n * size A) + 8 * (n * (size A + 1) + 1) + 6) := by
      have hs := Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => Finset.sum_le_sum (s := Finset.univ) (fun j _ => hentry i j))
      omega
    _ = _ := by simp [Nat.mul_assoc]

theorem size_mul_le {m d e : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (B : Matrix (Fin d) (Fin e) ℚ) :
    size (A * B) ≤ (encNat m).length + (encNat e).length +
      m * e * (2 * d + 6 * (size A + size B) + 11) := by
  let D := denLcm A * denLcm B
  have hD : 0 < D := Nat.mul_pos (denLcm_pos A) (denLcm_pos B)
  have hden : ∀ i j, ((A * B) i j).den ∣ D := by
    intro i j
    change (∑ t, A i t * B t j).den ∣ D
    apply sum_den_dvd
    intro t _
    exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul
      (Matrix.den_dvd_iff.mp (dvd_refl A.den) i t)
      (Matrix.den_dvd_iff.mp (dvd_refl B.den) t j))
  have hmag : ∀ i j, |((A * B) i j : ℝ)| ≤ (2 : ℝ) ^ (d + size A + size B) := by
    intro i j
    change |((∑ t, A i t * B t j : ℚ) : ℝ)| ≤ _
    push_cast
    calc
      |∑ t, (A i t : ℝ) * B t j| ≤ ∑ t, |(A i t : ℝ) * B t j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin d, (2 : ℝ) ^ size A * 2 ^ size B := by
        apply Finset.sum_le_sum
        intro t _
        rw [abs_mul]
        exact mul_le_mul (abs_entry_lt_two_pow_size A i t).le
          (abs_entry_lt_two_pow_size B t j).le (abs_nonneg _) (by positivity)
      _ = d * ((2 : ℝ) ^ size A * 2 ^ size B) := by simp
      _ ≤ (2 : ℝ) ^ d * ((2 : ℝ) ^ size A * 2 ^ size B) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (Nat.lt_two_pow_self : d < 2 ^ d).le
      _ = (2 : ℝ) ^ (d + size A + size B) := by simp only [pow_add]; ring
  have hb : D.size ≤ size A + size B + 2 := by
    have hm := Encoding.natSize_mul_le (denLcm A) (denLcm B)
    have ha := Encoding.denLcm_size_le A
    have hb := Encoding.denLcm_size_le B
    change (denLcm A * denLcm B).size ≤ _
    omega
  have he := size_le_of_entry_bound (A * B) D (d + size A + size B) hD hden hmag
  have ht : 2 * (d + size A + size B) + 4 * D.size + 3 ≤
      2 * d + 6 * (size A + size B) + 11 := by omega
  have hm := Nat.mul_le_mul_left (m * e) ht
  omega

theorem size_transpose {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) :
    size A.transpose = size A := by
  simp only [Encoding.size_eq_sum, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  omega

end LinftySVP.Preprocessing
