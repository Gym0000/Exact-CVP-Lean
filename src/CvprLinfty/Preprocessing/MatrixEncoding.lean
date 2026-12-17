module

public import CvprLinfty.Preprocessing.BasisEncoding

@[expose] public section


/-!
# Exact preprocessing representations: MatrixEncoding

Mathematical proof adaptation from CvprFasterSVP commit
`d8186b6ad658de94fc5fc63c4c8027f9c1525904`, A4ProgramMatrixBounds.lean
(excluding its old projectedAt wrapper).
Only the frozen rational encodings and mathematical definitions are imported.
The original program/library modules and their unverified implementation chains
are NOT imported. These are bit-length estimates, not runtime certificates.
-/

noncomputable section
namespace CvprLinfty.Preprocessing

open CvprFasterSVP.GDD26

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

theorem size_sub_le {m d : ℕ} (A B : Matrix (Fin m) (Fin d) ℚ) :
    size (A - B) ≤ (encNat m).length + (encNat d).length +
      m * d * (6 * (size A + size B) + 13) := by
  let D := denLcm A * denLcm B
  have hD : 0 < D := Nat.mul_pos (denLcm_pos A) (denLcm_pos B)
  have hden : ∀ i j, ((A - B) i j).den ∣ D := by
    intro i j
    exact (Rat.sub_den_dvd _ _).trans (Nat.mul_dvd_mul
      (Matrix.den_dvd_iff.mp (dvd_refl A.den) i j)
      (Matrix.den_dvd_iff.mp (dvd_refl B.den) i j))
  have hmag : ∀ i j, |((A - B) i j : ℝ)| ≤ (2 : ℝ) ^ (size A + size B + 1) := by
    intro i j
    have ha : |(A i j : ℝ)| ≤ (2 : ℝ) ^ (size A + size B) :=
      (abs_entry_lt_two_pow_size A i j).le.trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hb : |(B i j : ℝ)| ≤ (2 : ℝ) ^ (size A + size B) :=
      (abs_entry_lt_two_pow_size B i j).le.trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    change |((A i j - B i j : ℚ) : ℝ)| ≤ _
    rw [Rat.cast_sub, pow_succ]
    exact (abs_sub _ _).trans (by linarith)
  have hb : D.size ≤ size A + size B + 2 := by
    have hm := Encoding.natSize_mul_le (denLcm A) (denLcm B)
    have ha := Encoding.denLcm_size_le A
    have hb := Encoding.denLcm_size_le B
    change (denLcm A * denLcm B).size ≤ _
    omega
  have he := size_le_of_entry_bound (A - B) D (size A + size B + 1) hD hden hmag
  have ht : 2 * (size A + size B + 1) + 4 * D.size + 3 ≤
      6 * (size A + size B) + 13 := by omega
  have hm := Nat.mul_le_mul_left (m * d) ht
  omega

theorem size_transpose {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) :
    size A.transpose = size A := by
  simp only [Encoding.size_eq_sum, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  omega

theorem encNat_length_le_three_mul {n s : ℕ} (hs : 1 ≤ s) (hn : n ≤ s) :
    (encNat n).length ≤ 3 * s := by
  have he := Encoding.encNat_length_le_value n
  omega

theorem size_mul_polynomial {m d f s c e : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (B : Matrix (Fin d) (Fin f) ℚ)
    (hs : 1 ≤ s) (he : 1 ≤ e) (hm : m ≤ s) (hd : d ≤ s) (hf : f ≤ s)
    (hA : size A ≤ c * s ^ e) (hB : size B ≤ c * s ^ e) :
    size (A * B) ≤ (12 * c + 19) * s ^ (e + 2) := by
  have hpow : s ≤ s ^ e := by
    simpa only [pow_one] using Nat.pow_le_pow_right hs he
  have h1 : 1 ≤ s ^ e := Nat.one_le_pow _ _ hs
  have hhead := Nat.add_le_add (encNat_length_le_three_mul hs hm)
    (encNat_length_le_three_mul hs hf)
  have ht : 2 * d + 6 * (size A + size B) + 11 ≤ (12 * c + 13) * s ^ e := by
    nlinarith
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul hm hf) ht
  have heq : s * s * ((12 * c + 13) * s ^ e) = (12 * c + 13) * s ^ (e + 2) := by
    rw [pow_add, pow_two]
    ring
  rw [heq] at hmul
  have hpow' : s ≤ s ^ (e + 2) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hs (by omega : 1 ≤ e + 2)
  have hbase := size_mul_le A B
  nlinarith

theorem size_sub_polynomial {m d s c e : ℕ}
    (A B : Matrix (Fin m) (Fin d) ℚ)
    (hs : 1 ≤ s) (he : 1 ≤ e) (hm : m ≤ s) (hd : d ≤ s)
    (hA : size A ≤ c * s ^ e) (hB : size B ≤ c * s ^ e) :
    size (A - B) ≤ (12 * c + 19) * s ^ (e + 2) := by
  have h1 : 1 ≤ s ^ e := Nat.one_le_pow _ _ hs
  have hhead := Nat.add_le_add (encNat_length_le_three_mul hs hm)
    (encNat_length_le_three_mul hs hd)
  have ht : 6 * (size A + size B) + 13 ≤ (12 * c + 13) * s ^ e := by nlinarith
  have hdim : m * d ≤ s * s := Nat.mul_le_mul hm hd
  have hmul := Nat.mul_le_mul hdim ht
  have heq : s * s * ((12 * c + 13) * s ^ e) = (12 * c + 13) * s ^ (e + 2) := by
    rw [pow_add, pow_two]
    ring
  rw [heq] at hmul
  have hpow' : s ≤ s ^ (e + 2) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hs (by omega : 1 ≤ e + 2)
  have hbase := size_sub_le A B
  nlinarith

theorem size_inv_polynomial {n s c e : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hs : 1 ≤ s) (he : 1 ≤ e) (hn : n ≤ s) (hA : size A ≤ c * s ^ e) :
    size A⁻¹ ≤ (12 * c + 40) * s ^ (e + 3) := by
  have hpow : s ≤ s ^ e := by
    simpa only [pow_one] using Nat.pow_le_pow_right hs he
  have hpow2 : s * s ≤ s ^ (e + 1) := by
    simpa only [pow_succ] using Nat.mul_le_mul_right s hpow
  have hng' : n * size A ≤ c * s ^ (e + 1) := by
    simpa only [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul hn hA
  have ht : 4 * (n * n + n * size A) + 8 * (n * (size A + 1) + 1) + 6 ≤
      (12 * c + 26) * s ^ (e + 1) := by nlinarith
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul hn hn) ht
  have heq : s * s * ((12 * c + 26) * s ^ (e + 1)) =
      (12 * c + 26) * s ^ (e + 3) := by
    simp only [show e + 3 = (e + 1) + 2 by omega, pow_add, pow_two, pow_one]
    ring
  rw [heq] at hmul
  have hhead := encNat_length_le_three_mul hs hn
  have hpow' : s ≤ s ^ (e + 3) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hs (by omega : 1 ≤ e + 3)
  have hbase := size_inv_le A
  nlinarith

theorem size_projectedBasis_polynomial {m i d s : ℕ}
    (F : Matrix (Fin m) (Fin i) ℚ) (D : Matrix (Fin m) (Fin d) ℚ)
    (hs : 1 ≤ s) (hm : m ≤ s) (hi : i ≤ s) (hd : d ≤ s)
    (hF : size F ≤ s) (hD : size D ≤ s) :
    size (A4.projectedBasis F D) ≤ 8579047 * s ^ 14 := by
  have hsmall {q c e : ℕ} (hq : q ≤ s) (hc : 1 ≤ c) (he : 1 ≤ e) : q ≤ c * s ^ e := by
    have hp : s ≤ s ^ e := by
      simpa only [pow_one] using Nat.pow_le_pow_right hs he
    have hc' := Nat.mul_le_mul_right (s ^ e) hc
    simp only [one_mul] at hc'
    exact hq.trans (hp.trans hc')
  have hFt : size F.transpose ≤ s := by rwa [size_transpose]
  have hgram : size (F.transpose * F) ≤ 31 * s ^ 3 := by
    simpa using size_mul_polynomial F.transpose F hs (by decide : 1 ≤ 1) hi hm hi
      (hsmall hFt (by decide : 1 ≤ 1) (by decide : 1 ≤ 1))
      (hsmall hF (by decide : 1 ≤ 1) (by decide : 1 ≤ 1))
  have hinv : size (F.transpose * F)⁻¹ ≤ 412 * s ^ 6 := by
    simpa using size_inv_polynomial (F.transpose * F) hs (by decide : 1 ≤ 3) hi hgram
  have hfirst : size (F * (F.transpose * F)⁻¹) ≤ 4963 * s ^ 8 := by
    simpa using size_mul_polynomial F (F.transpose * F)⁻¹ hs (by decide : 1 ≤ 6) hm hi hi
      (hsmall hF (by decide : 1 ≤ 412) (by decide : 1 ≤ 6)) hinv
  have hsecond : size (F * (F.transpose * F)⁻¹ * F.transpose) ≤ 59575 * s ^ 10 := by
    simpa using size_mul_polynomial (F * (F.transpose * F)⁻¹) F.transpose hs
      (by decide : 1 ≤ 8) hm hi hm hfirst
      (hsmall hFt (by decide : 1 ≤ 4963) (by decide : 1 ≤ 8))
  have hthird : size (F * (F.transpose * F)⁻¹ * F.transpose * D) ≤ 714919 * s ^ 12 := by
    simpa using size_mul_polynomial (F * (F.transpose * F)⁻¹ * F.transpose) D hs
      (by decide : 1 ≤ 10) hm hm hd hsecond
      (hsmall hD (by decide : 1 ≤ 59575) (by decide : 1 ≤ 10))
  have hfinal := size_sub_polynomial D (F * (F.transpose * F)⁻¹ * F.transpose * D) hs
    (by decide : 1 ≤ 12) hm hd
    (hsmall hD (by decide : 1 ≤ 714919) (by decide : 1 ≤ 12)) hthird
  simpa only [A4.projectedBasis, A4.orthogonalProjection, Matrix.sub_mul,
    Matrix.one_mul] using hfinal

theorem size_column_block_le {m n d : ℕ} (B : Matrix (Fin m) (Fin n) ℚ)
    (f : Fin d → Fin n) (hf : Function.Injective f) (hd : d ≤ n) :
    size (fun r c => B r (f c)) ≤ size B := by
  have hhead : (encNat d).length ≤ (encNat n).length := by
    simp only [encNat_length, Nat.size_eq_bits_len]
    have h := Nat.size_le_size hd
    omega
  have hrow (r : Fin m) : (∑ c : Fin d, (encRat (B r (f c))).length) ≤
      ∑ c : Fin n, (encRat (B r c)).length := by
    apply Finset.sum_le_sum_of_injOn f (by intro a _ b _ hab; exact hf hab)
      (Finset.subset_univ _)
    · intro c _
      rfl
    · intro c _ _
      exact Nat.zero_le _
  have hsum := Finset.sum_le_sum (s := Finset.univ) (by intro r _; exact hrow r)
  rw [Encoding.size_eq_sum (m := m) (d := d) (fun r c => B r (f c)), Encoding.size_eq_sum B]
  exact Nat.add_le_add (Nat.add_le_add_left hhead _) hsum

end CvprLinfty.Preprocessing
