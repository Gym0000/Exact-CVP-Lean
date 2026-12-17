module

public import CvprLinfty.Preprocessing.Encoding
public import CvprLinfty.Lattice.Basic
public import CvprVendor.GDD26.A4Math

@[expose] public section


/-!
# Exact preprocessing representations: BasisEncoding

Mathematical proof adaptation from CvprFasterSVP commit
`d8186b6ad658de94fc5fc63c4c8027f9c1525904`, A4ProgramBounds.lean
(no old program or boundary definitions).
Only the frozen rational encodings and mathematical definitions are imported.
The original program/library modules and their unverified implementation chains
are NOT imported. These are bit-length estimates, not runtime certificates.
-/

noncomputable section
namespace CvprLinfty.Preprocessing

open CvprFasterSVP.GDD26

variable {m d n : ℕ}

theorem abs_entry_lt_two_pow_size {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (r : Fin m) (j : Fin d) : |(A r j : ℝ)| < (2 : ℝ) ^ size A := by
  have hentry : (encRat (A r j)).length ≤ size A := by
    rw [Encoding.size_eq_sum]
    have hrow : (encRat (A r j)).length ≤ ∑ c : Fin d, (encRat (A r c)).length :=
      Finset.single_le_sum (f := fun c : Fin d => (encRat (A r c)).length)
        (fun c _ => Nat.zero_le _) (Finset.mem_univ j)
    have hsum : (∑ c : Fin d, (encRat (A r c)).length) ≤
        ∑ a : Fin m, ∑ c : Fin d, (encRat (A a c)).length :=
      Finset.single_le_sum (f := fun a : Fin m => ∑ c : Fin d, (encRat (A a c)).length)
        (fun a _ => Nat.zero_le _) (Finset.mem_univ r)
    omega
  have hbits : (A r j).num.natAbs.size ≤ size A := by
    rw [Encoding.encRat_length] at hentry
    omega
  have hq : |(A r j : ℝ)| ≤ ((A r j).num.natAbs : ℝ) := by
    have he : ((A r j).num : ℝ) = (A r j : ℝ) * (A r j).den := by
      exact_mod_cast (Rat.mul_den_eq_num (A r j)).symm
    have habs : (((A r j).num.natAbs : ℕ) : ℝ) =
        |(A r j : ℝ)| * (A r j).den := by
      simp only [Nat.cast_natAbs, Int.cast_abs, he, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (A r j).den : (0 : ℝ) ≤ (A r j).den)]
    rw [habs]
    exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast (A r j).den_pos)
  exact hq.trans_lt (by exact_mod_cast (Nat.size_le.mp hbits))

theorem entry_den_dvd_of_mem_lattice {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) {v : Fin m → ℚ}
    (hv : v ∈ CvprFasterSVP.GDD26.lattice A) (r : Fin m) : (v r).den ∣ denLcm A := by
  obtain ⟨z, rfl⟩ := hv
  change (∑ j, A r j * (z j : ℚ)).den ∣ denLcm A
  have hentry (j : Fin d) : (A r j * (z j : ℚ)).den ∣ denLcm A := by
    have h := Rat.mul_den_dvd (A r j) (z j : ℚ)
    simp only [Rat.den_intCast, mul_one] at h
    exact h.trans (Matrix.den_dvd_iff.mp (dvd_refl A.den) r j)
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (hentry j) ih)

theorem encRat_length_le_of_abs_le_pow (q : ℚ) (D b : ℕ)
    (hD : 0 < D) (hden : q.den ∣ D) (hq : |(q : ℝ)| ≤ (2 : ℝ) ^ b) :
    (encRat q).length ≤ 2 * b + 4 * D.size + 3 := by
  have hdenle : q.den ≤ D := Nat.le_of_dvd hD hden
  have hdenbits : q.den.size ≤ D.size := Nat.size_le_size hdenle
  have hnum : (q.num.natAbs : ℝ) = |(q : ℝ)| * (q.den : ℝ) := by
    have he : (q.num : ℝ) = (q : ℝ) * (q.den : ℝ) := by
      exact_mod_cast (Rat.mul_den_eq_num q).symm
    calc
      (q.num.natAbs : ℝ) = |(q.num : ℝ)| := by
        simp only [Nat.cast_natAbs, Int.cast_abs]
      _ = |(q : ℝ)| * (q.den : ℝ) := by
        rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg q.den : (0 : ℝ) ≤ q.den)]
  have hmag : (q.num.natAbs : ℝ) < (2 : ℝ) ^ (b + D.size) := by
    rw [hnum, pow_add]
    calc
      |(q : ℝ)| * (q.den : ℝ) ≤ (2 : ℝ) ^ b * D :=
        mul_le_mul hq (by exact_mod_cast hdenle) (Nat.cast_nonneg _)
          (by positivity)
      _ < (2 : ℝ) ^ b * 2 ^ D.size :=
        mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_size_self D) (by positivity)
  have hnumbits : q.num.natAbs.size ≤ b + D.size :=
    Nat.size_le.mpr (by exact_mod_cast hmag)
  rw [Encoding.encRat_length]
  omega

theorem size_le_of_entry_bound {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (D b : ℕ) (hD : 0 < D) (hden : ∀ r j, (A r j).den ∣ D)
    (hmag : ∀ r j, |(A r j : ℝ)| ≤ (2 : ℝ) ^ b) :
    size A ≤ (encNat m).length + (encNat d).length +
      m * d * (2 * b + 4 * D.size + 3) := by
  rw [Encoding.size_eq_sum]
  apply Nat.add_le_add_left
  calc
    (∑ r : Fin m, ∑ j : Fin d, (encRat (A r j)).length) ≤
        ∑ _r : Fin m, ∑ _j : Fin d, (2 * b + 4 * D.size + 3) := by
      apply Finset.sum_le_sum
      intro r _
      exact Finset.sum_le_sum fun j _ =>
        encRat_length_le_of_abs_le_pow (A r j) D b hD (hden r j) (hmag r j)
    _ = m * d * (2 * b + 4 * D.size + 3) := by simp [Nat.mul_assoc]

end CvprLinfty.Preprocessing
