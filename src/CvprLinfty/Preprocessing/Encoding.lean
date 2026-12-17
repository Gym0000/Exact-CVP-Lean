module

public import CvprVendor.GDD26.EncodingLemmas
public import CvprVendor.GDD26.Hermite

@[expose] public section


/-!
# Exact preprocessing representations: Encoding

Mathematical proof adaptation from CvprFasterSVP commit
`d8186b6ad658de94fc5fc63c4c8027f9c1525904`, LibArithmetic.lean
(selected arithmetic representation lemmas only).
Only the frozen rational encodings and mathematical definitions are imported.
The original program/library modules and their unverified implementation chains
are NOT imported. These are bit-length estimates, not runtime certificates.
-/

noncomputable section
namespace CvprLinfty.Preprocessing.Encoding

open CvprFasterSVP.GDD26

variable {m d n : ℕ}

theorem encRat_length (q : ℚ) :
    (encRat q).length = 2 * (q.num.natAbs.size + q.den.size) + 3 := by
  simp only [encRat, encInt, List.length_append, List.length_cons, encNat_length,
    Nat.size_eq_bits_len]
  omega

theorem natSize_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  nlinarith

theorem denLcm_dvd_prod (A : Matrix (Fin m) (Fin d) ℚ) :
    denLcm A ∣ ∏ p : Fin m × Fin d, (A p.1 p.2).den := by
  apply Matrix.den_dvd_iff.mpr
  intro i j
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))

theorem denLcm_size_le_sum (A : Matrix (Fin m) (Fin d) ℚ) :
    (denLcm A).size ≤ 1 + ∑ p : Fin m × Fin d, (A p.1 p.2).den.size := by
  have hp : 0 < ∏ p : Fin m × Fin d, (A p.1 p.2).den :=
    Finset.prod_pos (by intro p _; exact Rat.den_pos _)
  have hle := Nat.le_of_dvd hp (denLcm_dvd_prod A)
  have hprod : (∏ p : Fin m × Fin d, (A p.1 p.2).den) ≤
      2 ^ (∑ p : Fin m × Fin d, (A p.1 p.2).den.size) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (by intro p _; exact (Nat.lt_size_self _).le)
  apply Nat.size_le.mpr
  exact (hle.trans hprod).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem mul_num_natAbs_le (q r : ℚ) :
    (q * r).num.natAbs ≤ q.num.natAbs * r.num.natAbs := by
  have h := congrArg Int.natAbs (Rat.num_mul_num_eq_num_mul_gcd q r)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
  have hg : 0 < (q.num * r.num).natAbs.gcd (q.den * r.den) :=
    Nat.gcd_pos_of_pos_right _ (Nat.mul_pos q.den_pos r.den_pos)
  simp only [Int.natAbs_mul] at hg
  simpa only [Nat.mul_one, ← h] using Nat.mul_le_mul_left (q * r).num.natAbs hg

theorem encRat_mul_length_le (q r : ℚ) :
    (encRat (q * r)).length ≤ (encRat q).length + (encRat r).length := by
  have hn := (Nat.size_le_size (mul_num_natAbs_le q r)).trans
    (natSize_mul_le q.num.natAbs r.num.natAbs)
  have hd := (Nat.size_le_size (Nat.le_of_dvd (Nat.mul_pos q.den_pos r.den_pos)
    (Rat.mul_den_dvd q r))).trans (natSize_mul_le q.den r.den)
  simp only [encRat_length]
  omega

theorem encRat_nat_mul_length_le (D : ℕ) (q : ℚ) :
    (encRat ((D : ℚ) * q)).length ≤ (encRat q).length + 2 * D.size + 5 := by
  have h := encRat_mul_length_le (D : ℚ) q
  simp only [encRat_length, Rat.num_natCast, Rat.den_natCast, Nat.size_one,
    Int.natAbs_natCast] at h ⊢
  omega

theorem size_eq_sum (A : Matrix (Fin m) (Fin d) ℚ) :
    size A = (encNat m).length + (encNat d).length +
      ∑ i : Fin m, ∑ j : Fin d, (encRat (A i j)).length := by
  simp [size, encMat, List.length_flatten, List.map_ofFn, List.sum_ofFn,
    length_encVec, Nat.add_assoc]

theorem denLcm_size_le (A : Matrix (Fin m) (Fin d) ℚ) :
    (denLcm A).size ≤ size A + 1 := by
  have hsum : (∑ p : Fin m × Fin d, (A p.1 p.2).den.size) ≤
      ∑ i : Fin m, ∑ j : Fin d, (encRat (A i j)).length := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    change (A i j).den.size ≤ (encRat (A i j)).length
    rw [encRat_length]
    omega
  have hs := size_eq_sum A
  have hd := denLcm_size_le_sum A
  omega

theorem encNat_length_le_value (a : ℕ) : (encNat a).length ≤ 2 * a + 1 := by
  have hs : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [encNat_length, Nat.size_eq_bits_len]
  omega

theorem basis_dim_le_size (B : Matrix (Fin n) (Fin n) ℚ) : n ≤ size B := by
  have hs := size_ge B
  nlinarith

end CvprLinfty.Preprocessing.Encoding
