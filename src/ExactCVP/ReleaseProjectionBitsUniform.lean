import ExactCVP.ReleaseProjectionBitsGram

/-!
# A uniform bit budget at every prefix cut

Clear all denominators of the original matrix and target once. Each dot
product then costs a squared scale. At cut `k` the two determinants have
a common scale of degree `2 * (k + 1)` in the original denominator.
-/

namespace CVPRelease.ProjectionBits

open Spec Spine CVPBase CVPBase.Distance RationalChart
open scoped Matrix

/-- The original matrix and target have `m * (n + 1)` denominators.
One more field pays for the magnitude of a single numerator. -/
def inputBits (m n B : ℕ) : ℕ := m * (B + n * B) + B

/-- A common budget for residual coordinates and squared lengths.
The last bit makes both inequalities strict. -/
def poly (m n B : ℕ) : ℕ :=
  let b := inputBits m n B
  detBits (n + 1) (m + (b + b)) + 1

theorem poly_eq (m n B : ℕ) :
    poly m n B = (n + 1) ^ 2 + (n + 1) * (m + 2 * ((m * (n + 1) + 1) * B)) + 1 := by
  unfold poly detBits inputBits
  ring

/-- An upper bound by a single fourth power with no condition on the dimensions. -/
theorem poly_le_fourth (m n B : ℕ) : poly m n B ≤ (m + n + B + 2) ^ 4 := by
  rw [poly_eq]
  ring_nf
  omega

variable {m n B k : ℕ} {A : Basis m n} {t u v : Fin m → ℚ}

/-- The product includes the target denominators even when `n = 0`. -/
theorem denominator_bound (ha : ∀ i j, Fits B (A i j)) (ht : ∀ i, Fits B (t i)) :
    denominator A t ≤ 2 ^ (m * (B + n * B)) := by
  rw [denominator]
  calc
    _ ≤ ∏ _i : Fin m, (2 : ℕ) ^ (B + n * B) := by
      apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      intro i _
      rw [pow_add, Nat.mul_comm n B, pow_mul]
      apply Nat.mul_le_mul (ht i).2.le
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        Finset.prod_le_prod₀ (s := Finset.univ) (f := fun j => (A i j).den)
          (g := fun _ => (2 : ℕ) ^ B) (fun _ _ => Nat.zero_le _)
          (fun j _ => (ha i j).2.le)
    _ = _ := by simp [← pow_mul, Nat.mul_comm]

/-- A bound for any rational whose denominator divides a given product. -/
theorem cleared_of_fits {D c : ℕ} {x : ℚ} (hd : D ≤ 2 ^ c)
    (hx : Fits B x) (hdiv : x.den ∣ D) : Cleared (D : ℚ) (c + B) x := by
  refine cleared_iff.mpr ⟨clear D x, clear_eq x hdiv, ?_⟩
  rw [clear_eq x hdiv, abs_mul, Nat.abs_cast, pow_add]
  exact mul_le_mul (by exact_mod_cast hd)
    ((ShortBits.rat_abs_le x).trans (pow_le_pow_right₀ (by norm_num) hx.size.1))
    (abs_nonneg x) (by positivity)

/-- The same witnesses work at every cut, for every column and for the target. -/
theorem common_scale (ha : ∀ i j, Fits B (A i j)) (ht : ∀ i, Fits B (t i)) :
    ∃ d : ℚ, d ≠ 0 ∧ Cleared d (inputBits m n B) 1 ∧
      (∀ i j, Cleared d (inputBits m n B) (A i j)) ∧
      ∀ i, Cleared d (inputBits m n B) (t i) := by
  have hd := denominator_bound ha ht
  refine ⟨denominator A t, (Nat.cast_ne_zero.mpr (denominator_pos A t).ne'), ?_,
    fun i j => cleared_of_fits hd (ha i j) (entry_dvd A t i j),
    fun i => cleared_of_fits hd (ht i) (target_dvd A t i)⟩
  refine cleared_iff.mpr ⟨(denominator A t : ℤ), by rw [Int.cast_natCast, mul_one], ?_⟩
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast hd.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ B))

/-- A unit row reads out one residual coordinate. -/
theorem Cleared.single {d : ℚ} {b : ℕ} (h : Cleared d b 1) (r i : Fin m) :
    Cleared d b ((Pi.single r 1 : Fin m → ℚ) i) := by
  by_cases hi : i = r
  · simpa only [hi, Pi.single_eq_same] using h
  rw [Pi.single_eq_of_ne hi]
  exact cleared_iff.mpr ⟨0, by simp, by simp⟩

/-- The prefix hypothesis alone suffices for the pairing estimate. -/
theorem projectOff_dot_fits_of_cleared (hk : k ≤ n)
    (hc : LinearIndependent ℚ (prefixMatrix A k hk).col) {d : ℚ} {b : ℕ}
    (hd : d ≠ 0) (h1 : Cleared d b 1) (ha : ∀ i j, Cleared d b (A i j))
    (hu : ∀ i, Cleared d b (u i)) (hv : ∀ i, Cleared d b (v i)) :
    Fits (detBits (n + 1) (m + (b + b)) + 1) (u ⬝ᵥ projectOff A k v) := by
  rw [projectOff_eq, ← columnLattice_prefixMatrix A hk]
  exact (projectAway_dot_fits hc hd h1 (fun i j => ha i (j.castLE hk)) hu hv).mono
    (Nat.succ_le_succ (detBits_mono (Nat.succ_le_succ hk) le_rfl))

/-- Moving the projection off the left argument leaves the pairing unchanged. -/
theorem projectOff_pairing (A : Basis m n) (k : ℕ) (u v : Fin m → ℚ) :
    projectOff A k u ⬝ᵥ projectOff A k v = u ⬝ᵥ projectOff A k v := by
  rw [projectOff_eq, projectOff_eq]
  have h := mem_rationalOrthogonal_iff.mp
    (projectAway_mem (rationalSpan (prefixLattice A k)) v) _ (sub_projectAway_mem _ u)
  rw [sub_dotProduct, sub_eq_zero] at h
  exact h.symm

/-- Each target coordinate after any cut, without a target span premise. -/
theorem projectOff_fits (hA : LinearIndependent ℚ A.col)
    (ha : ∀ i j, Fits B (A i j)) (ht : ∀ i, Fits B (t i)) (hk : k ≤ n) (r : Fin m) :
    Fits (poly m n B) (projectOff A k t r) := by
  obtain ⟨d, hd, h1, hC, hv⟩ := common_scale ha ht
  rw [← single_one_dotProduct r (projectOff A k t)]
  exact projectOff_dot_fits_of_cleared hk (linearIndependent_prefixMatrix hA hk)
    hd h1 hC (h1.single r) hv

/-- The same bound covers all columns, including those killed by the projection. -/
theorem projectOff_col_fits (hA : LinearIndependent ℚ A.col)
    (ha : ∀ i j, Fits B (A i j)) (hk : k ≤ n) (j : Fin n) (r : Fin m) :
    Fits (poly m n B) (projectOff A k (A.col j) r) :=
  projectOff_fits hA ha (fun i => ha i j) hk r

/-- Squared residual length, with no second clearing of the output vector. -/
theorem projectOff_sq_fits (hA : LinearIndependent ℚ A.col)
    (ha : ∀ i j, Fits B (A i j)) (ht : ∀ i, Fits B (t i)) (hk : k ≤ n) :
    Fits (poly m n B) (projectOff A k t ⬝ᵥ projectOff A k t) := by
  obtain ⟨d, hd, h1, hC, hv⟩ := common_scale ha ht
  rw [projectOff_pairing]
  exact projectOff_dot_fits_of_cleared hk (linearIndependent_prefixMatrix hA hk)
    hd h1 hC hv hv

/-- Column `j` is orthogonalized by the cut immediately before it. -/
theorem rationalGS_eq_projectOff (A : Basis m n) (j : Fin n) :
    rationalGS A j = projectOff A j.val (A.col j) := by
  rw [rationalGS_eq_projectAway, projectOff_eq]

theorem rationalGS_fits (hA : LinearIndependent ℚ A.col)
    (ha : ∀ i j, Fits B (A i j)) (j : Fin n) (r : Fin m) :
    Fits (poly m n B) (rationalGS A j r) := by
  rw [rationalGS_eq_projectOff]
  exact projectOff_col_fits hA ha j.isLt.le j r

theorem gsLengthSq_fits (hA : LinearIndependent ℚ A.col)
    (ha : ∀ i j, Fits B (A i j)) (j : Fin n) :
    Fits (poly m n B) (gsLengthSq A j) := by
  rw [gsLengthSq, rationalGS_eq_projectOff]
  exact projectOff_sq_fits hA ha (fun i => ha i j) j.isLt.le

/-- Both outputs of the chart's executable Gram–Schmidt computation. -/
theorem exact_gs_fits (hA : LinearIndependent ℚ A.col)
    (ha : ∀ i j, Fits B (A i j)) (j : Fin n) :
    (∀ r, Fits (poly m n B) (Exact.gs A j r)) ∧
      Fits (poly m n B) (Exact.lengthSq A j) := by
  rw [Exact.gs_eq, Exact.lengthSq_eq]
  exact ⟨rationalGS_fits hA ha j, gsLengthSq_fits hA ha j⟩

end CVPRelease.ProjectionBits
