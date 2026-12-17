import ExactCVP.ReleaseGridSteps
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Geometric endpoints for the preprocessing grid

A separation bound controls all nonzero summands at the starting width.
At the other end, binary combinations of the supplied basis give one
short representative in each parity class. No reduced basis is needed.
-/

noncomputable section
namespace CVPRelease.Grid

open CVP.RankGap CVP.GaussianMass CVP.ParityMass
open CVP.ParityMass.Discrete (rank converges)

variable {E : Type*} [NormedAddCommGroup E] (L : AddSubgroup E)
    {n : ℕ} {s r B : ℝ}

/-- A lower bound for the norm of every nonzero lattice vector. -/
def Separated (r : ℝ) : Prop := ∀ x : L, (x:E) ≠ 0 → r ≤ ‖(x:E)‖

/-- A bound on the lengths of the integral basis vectors in coordinates c. -/
def BasisBound (c : L ≃+ (Fin n → ℤ)) (B : ℝ) : Prop :=
  ∀ j, ‖(c.symm (Pi.single j 1) : E)‖ ≤ B

theorem rank_of_coords (c : L ≃+ (Fin n → ℤ)) : rank L = n := by
  let e : L.toIntSubmodule ≃ₗ[ℤ] (Fin n → ℤ) := c.toIntLinearEquiv
  exact e.finrank_eq.trans ((Module.finrank_pi ℤ).trans (Fintype.card_fin n))

/-- Binary digits use each basis vector at most once. -/
theorem digits_norm (c : L ≃+ (Fin n → ℤ)) (hb : 0 ≤ B) (hc : BasisBound L c B)
    (i : Fin n → Fin 2) : ‖((digits c 2 i : L) : E)‖ ≤ (n:ℝ) * B := by
  let f : (Fin n → ℤ) →+ E := L.subtype.comp c.symm.toAddMonoidHom
  let z := fun j => (i j : ℤ)
  have each (j : Fin n) : ‖f (Pi.single j (z j))‖ ≤ B := by
    have bit : (i j).val = 0 ∨ (i j).val = 1 := by omega
    rcases bit with h | h
    · simpa [z, h] using hb
    · simpa [z, h] using (show ‖f (Pi.single j 1)‖ ≤ B from hc j)
  change ‖f z‖ ≤ _
  rw [← Finset.univ_sum_single z, map_sum]
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => B) (fun j _ => each j)

/-- The separation cutoff includes every nonzero point, even at equality. -/
theorem mass_split (hr : 0 < r) (gap : Separated L r) (sm : FiniteMass (L:Set E) s) :
    mass (L:Set E) s = 1 +
      ∑' i : {k : L // r^2 ≤ ‖(k:E)‖^2}, weight s (i.val:E) := by
  classical
  let w := fun k : L => weight s (k:E)
  let A : Set L := {k | r^2 ≤ ‖(k:E)‖^2}
  have hw : Summable w := sm
  change (∑' k, w k) = 1 + ∑' i : A, w i.val
  rw [hw.tsum_eq_add_tsum_ite 0, tsum_subtype A w]
  congr 1
  · simp [w, weight]
  refine tsum_congr fun k => ?_
  by_cases h : k = 0
  · subst k
    have h0 : (0:L) ∉ A := by simp [A, hr.ne']
    rw [Set.indicator_of_notMem h0, ite_eq_left rfl]
  · have hk : k ∈ A := pow_le_pow_left₀ hr.le
      (gap k (fun e => h (Subtype.ext e))) 2
    rw [Set.indicator_of_mem hk, ite_eq_right h]

/-- A convenient sufficient condition for the half-exponent tail to be
strictly less than half the total mass, including in rank zero. -/
theorem tail_factor_lt_half (hs : 0 < s) (small : ((n:ℝ)+1)*s^2 ≤ r^2) :
    Real.exp (-Real.pi * r^2 / (2*s^2)) * Real.sqrt 2 ^ n < 1/2 := by
  have hlog : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
  have e : -Real.pi * r^2 / (2*s^2) < -((n:ℝ)+1) := by
    rw [div_lt_iff₀ (by positivity)]
    have hp : 0 < r^2 := lt_of_lt_of_le (by positivity) small
    linarith only [mul_lt_mul_of_pos_right Real.pi_gt_three hp, hp, small]
  have hroot : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot n) (Real.exp_pos _).le) ?_
  rw [lt_div_iff₀ (by norm_num), mul_assoc, ← pow_succ]
  have power : (2:ℝ)^(n+1) = Real.exp (↑(n+1) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [power, ← Real.exp_add, Real.exp_lt_one_iff]
  push_cast
  linarith only [e, mul_lt_mul_of_pos_left hlog (by positivity : 0 < (n:ℝ)+1)]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]

/-- The zero vector alone contributes one to every centered mass. -/
theorem one_le_mass (hs : 0 < s) : 1 ≤ mass (L:Set E) s := by
  have hw : Summable (fun k : L => weight s (k:E)) := finite_mass L hs
  have h := hw.le_tsum (0:L) (fun _ _ => (weight_pos ..).le)
  exact (show (1:ℝ) = weight s ((0:L):E) by simp [weight]).trans_le h

/-- A geometric small endpoint. No computation of the shortest length occurs. -/
theorem logRatio_small (hs : 0 < s) (hr : 0 < r) (gap : Separated L r)
    (small : ((rank L:ℝ)+1)*s^2 ≤ r^2) : logRatio L s < 1 := by
  have ps := mass_pos (finite_mass L hs)
  have ph := mass_pos (finite_mass L (half_pos hs))
  have tail := (half_tail L hs (r^2)).trans_lt (tail_factor_lt_half hs small)
  rw [div_lt_iff₀ ps] at tail
  have hm : mass (L:Set E) s < 2 := by
    linarith only [tail, mass_split L hr gap (finite_mass L hs)]
  rw [logRatio, Real.logb_lt_iff_lt_rpow (by norm_num) (div_pos ps ph), Real.rpow_one,
    div_lt_iff₀ ph]
  linarith only [hm, one_le_mass L (half_pos hs)]

/-- Scaling the parity bucket by one half identifies its opposite pairs
with the point pairs used in `centered_from_shift`. -/
theorem parity_bucket_lower (hs : 0 < s) (x : E) :
    weight s x * mass (L:Set E) (s/2) ≤ bucket L x 0 s := by
  have h := (centered_from_shift (converges L (half_pos hs) ((1/2:ℝ) • x) 0)).2
  have eq : energy 0 (s/2) ((1/2:ℝ) • x) = weight s x := by
    rw [energy_zero, weight, weight, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    congr 1
    ring
  rw [eq] at h
  rw [bucket_eq_shifted]
  simpa only [relative, energy_zero, shifted] using h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem half_le_weight (hs : 0 < s) {x : E} (hx : 3 * ‖x‖ ≤ s) :
    1/2 ≤ weight s x := by
  have log : (1:ℝ)/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have sq := pow_le_pow_left₀ (by positivity) hx 2
  have pi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg ‖x‖)
  have bound : Real.pi * ‖x‖^2 ≤ Real.log 2 * s^2 := by
    linarith only [pi, sq, sq_nonneg ‖x‖, mul_le_mul_of_nonneg_right log (sq_nonneg s)]
  rw [weight, show (1:ℝ)/2 = Real.exp (-Real.log 2) by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div], Real.exp_le_exp,
    le_div_iff₀ (by positivity)]
  linarith only [bound]

/-- A uniform half-mass lower bound on all the parity classes yields
at least n minus one bits of doubling. -/
theorem logRatio_large_of_reps (hs : 0 < s) {rep : (Fin n → Fin 2) → L}
    (part : Representatives 2 rep) (short : ∀ i, 3 * ‖(rep i:E)‖ ≤ s) :
    (n:ℝ) - 1 ≤ logRatio L s := by
  have ps := mass_pos (finite_mass L hs)
  have ph := mass_pos (finite_mass L (half_pos hs))
  have each (i : Fin n → Fin 2) :
      1/2 * mass (L:Set E) (s/2) ≤ bucket L (rep i) 0 s :=
    (mul_le_mul_of_nonneg_right (half_le_weight hs (short i)) ph.le).trans
      (parity_bucket_lower L hs _)
  have partition_eq := parity_partition part (centered_converges (finite_mass L hs))
  simp only [relative_zero, zero_add] at partition_eq
  rw [logRatio, Real.le_logb_iff_rpow_le (by norm_num) (div_pos ps ph),
    Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast, le_div_iff₀ ph,
    partition_eq]
  calc
    _ = ∑ _i : Fin n → Fin 2, 1/2 * mass (L:Set E) (s/2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => each i

/-- A width of at least three times the sum bound for the basis lengths
suffices. The coordinates may come from any integral basis. -/
theorem logRatio_large (c : L ≃+ (Fin n → ℤ)) (hb : 0 ≤ B) (hc : BasisBound L c B)
    (hs : 0 < s) (large : 3 * ((n:ℝ) * B) ≤ s) : (n:ℝ) - 1 ≤ logRatio L s := by
  apply logRatio_large_of_reps L hs (digits_representatives c (by decide : 0 < 2))
  intro i
  exact (mul_le_mul_of_nonneg_left (digits_norm L c hb hc i) (by norm_num)).trans large

end CVPRelease.Grid
