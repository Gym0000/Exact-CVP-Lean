import ExactCVP.ReleaseVoteRateUniform

/-!
# Passing the padded estimate to a uniform exponent

The degree in the original input length is fixed before the slack.
Only that degree and a constant are rounded up. In particular the
exponent on the rank retains the real saving.
-/

namespace CVPRelease.VoteRate

open CVP.Parameters CVP.Checks.AVW.Minimum LinftySVP.Algorithm
open VoteEnter (guestCharge charge window capacity)

private theorem raise_bound {a x : ℝ} {d k C L v : ℕ} (ha : 0 ≤ a) (hd : a ≤ (d : ℝ))
    (hc : 0 < C) (cap : (v : ℝ) ≤ C * expTwo x * ((L : ℝ)+1)^k) :
    (v : ℝ)^a ≤ (C : ℝ)^d * expTwo (x*a) * ((L : ℝ)+1)^(k*d) := by
  have large (X : ℝ) (one : 1 ≤ X) : X^a ≤ X^d := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one hd
  have hc' : (1 : ℝ) ≤ C := by exact_mod_cast (show 1 ≤ C from hc)
  have hl : (1 : ℝ) ≤ ((L : ℝ)+1)^k := one_le_pow₀ (by simp)
  have pos := expTwo_pos x
  have expo : (expTwo x)^a = expTwo (x*a) := (Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) x a).symm
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) cap ha).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) pos.le,
    expo, pow_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (large _ hc') (expTwo_pos _).le)
    (large _ hl) (by positivity) (mul_nonneg (by positivity) (expTwo_pos _).le)

/-- A reusable uniform estimate for a natural cost with a real-power
upper bound. Neither size function has to be monotone. -/
theorem rate_of_scaled_power {M N V : Cost} {a r : ℝ} (hm : HasRate M 0)
    (hn : HasRate N r) (ha : 0 < a)
    (bound : ∀ i j, (V i j : ℝ) ≤ (M i j : ℝ) * (N i j : ℝ)^a) : HasRate V (a*r) := by
  obtain ⟨k, power⟩ := hn
  obtain ⟨m, factor⟩ := hm
  obtain ⟨d, hd⟩ := exists_nat_gt a
  refine ⟨m + k*d, fun η hη => ?_⟩
  obtain ⟨C, hc, side⟩ := power (η/2/a) (by positivity)
  obtain ⟨D, hd', coeff⟩ := factor (η/2) (by positivity)
  refine ⟨D * C^d, by positivity, fun i j => ?_⟩
  have expo : expTwo ((a*r+η)*i) =
      expTwo ((0+η/2)*i) * expTwo (((r+η/2/a)*i)*a) := by
    rw [← expTwo_add]
    congr 1
    field_simp
    ring
  have pos := expTwo_pos ((0+η/2)*i)
  refine (bound i j).trans ((mul_le_mul (coeff i j)
    (raise_bound ha.le hd.le hc (side i j)) (by positivity) (by positivity)).trans_eq ?_)
  rw [Nat.cast_mul, Nat.cast_pow, expo, pow_add]
  ring

/-- A side of rate `r` gives both physical resources rate `(3-θ)*r`.
The edge width can depend on both original sizes. The pointer needs only
the room inequality, and both address rates are unrestricted. -/
theorem padded_hasRate {N w h F p pc : Cost} {K : ℕ} {T : ℕ → ℕ} {δ θ r b c : ℝ}
    (Z : Program) (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (hθ : 0 < θ) (hle : θ ≤ min δ 1)
    (hw : HasRate w 0) (hn : HasRate N r) (hf : HasRate F b) (hc : HasRate pc c)
    (pos : ∀ i j, 0 < N i j) (hh : ∀ i j, h i j ≤ TilePrice.heightBound (w i j) (N i j).size)
    (room : ∀ i j, p i j + capacity (padSize (N i j) (h i j)) ≤ F i j) :
    let P := fun i j => padSize (N i j) (h i j)
    let g := fun i j => guestCharge Z T (Signed.precision (h i j)) (F i j) (p i j) (pc i j) (P i j)
    let e := fun i j => charge (window (h i j) (P i j) (p i j)) (pc i j) (P i j)
    HasRate (fun i j => (g i j).time + (e i j).time) ((3-θ)*r) ∧
    HasRate (fun i j => (g i j).ticks + (e i j).ticks) ((3-θ)*r) := by
  have width := paddedCoefficient_rate K Z hw hn hf hc
  have exp : 0 < 3-θ := by have := (le_min_iff.mp hle).2; linarith
  have both (i j : ℕ) := padded_rate Z (pc i j) rate hθ hle (pos i j) (hh i j) (room i j)
  exact ⟨rate_of_scaled_power width hn exp (fun i j => (both i j).1),
    rate_of_scaled_power width hn exp (fun i j => (both i j).2)⟩

#print axioms raise_bound
#print axioms rate_of_scaled_power
#print axioms padded_hasRate

end CVPRelease.VoteRate
