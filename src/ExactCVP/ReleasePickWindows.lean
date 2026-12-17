import ExactCVP.ReleasePickSearch
import ExactCVP.ReleaseSlackBounds

/-!
# The dyadic windows

The one-based leaf index i corresponds to tree depth 24 ℓ i. The upper rank
is tested at n w, while the lower rank uses r directly. Consecutive windows
are separated even with the extra factor n at the upper end.
-/

namespace CVPRelease.Pick

open CVP.Parameters

-- Primitive natural powers keep the executable definitions independent of
-- proof fields in the default monoid instance.

/-- Dyadic rounding of twice the original rank. -/
def N (n : ℕ) : ℕ := Nat.pow 2 (ell n)

/-- Number of candidates in the finite search. -/
def count (n : ℕ) : ℕ := Nat.pow (ell n) 3

/-- Squared scales are computed directly from the rational input variance. -/
def qSq (sSq : ℚ) (n i : ℕ) : ℚ := rescale sSq (Nat.pow (N n) (24 * i)) 1

def rSq (sSq : ℚ) (n i : ℕ) : ℚ := rescale sSq (Nat.pow (N n) (24 * i)) (Nat.pow (N n) 8)

def wSq (sSq : ℚ) (n i : ℕ) : ℚ := rescale sSq (Nat.pow (N n) (24 * i) * Nat.pow (N n) 4) 1

variable {n i : ℕ} {s : ℝ} {sSq : ℚ}

theorem N_eq (n : ℕ) : N n = 2 ^ ell n := rfl

theorem count_eq (n : ℕ) : count n = ell n ^ 3 := rfl

private theorem natPower (a b : ℕ) : Nat.pow a b = a ^ b := rfl

theorem ell_pos_iff (n : ℕ) : 0 < ell n ↔ 0 < n := by
  refine ⟨fun h => ?_, ell_pos⟩
  by_contra! hn
  simp [Nat.eq_zero_of_le_zero hn, ell] at h

theorem count_pos (hn : 0 < n) : 0 < count n := pow_pos (ell_pos hn) _

theorem two_mul_le_N (n : ℕ) : 2 * n ≤ N n := Nat.le_pow_clog (by decide) _

theorem N_pos (n : ℕ) : 0 < N n := pow_pos (by decide : 0 < (2 : ℕ)) _

theorem depth_le_maxDepth (hi : i ≤ count n) : 24 * ell n * i ≤ maxDepth n := by
  apply (Nat.mul_le_mul_left (24 * ell n) hi).trans_eq
  rw [count_eq, maxDepth]
  ring

noncomputable section

def q (s : ℝ) (n i : ℕ) : ℝ := s * (N n : ℝ) ^ (12 * i)

def r (s : ℝ) (n i : ℕ) : ℝ := q s n i / (N n : ℝ) ^ 4

def w (s : ℝ) (n i : ℕ) : ℝ := (N n : ℝ) ^ 2 * q s n i

/-- Radius used in the *upper* prefix test. -/
def upper (s : ℝ) (n i : ℕ) : ℝ := (n : ℝ) * w s n i

theorem one_le_N (n : ℕ) : (1 : ℝ) ≤ N n := by
  exact_mod_cast (show 1 ≤ N n from N_pos n)

theorem cast_N_pos (n : ℕ) : (0 : ℝ) < N n := zero_lt_one.trans_le (one_le_N n)

theorem q_pos (hs : 0 < s) (n i : ℕ) : 0 < q s n i :=
  mul_pos hs (pow_pos (cast_N_pos n) _)

theorem r_pos (hs : 0 < s) (n i : ℕ) : 0 < r s n i :=
  div_pos (q_pos hs n i) (pow_pos (cast_N_pos n) _)

theorem w_pos (hs : 0 < s) (n i : ℕ) : 0 < w s n i :=
  mul_pos (pow_pos (cast_N_pos n) _) (q_pos hs n i)

/-- The selected width occurs at an even depth in the averaging tree. -/
theorem q_eq_slack (s : ℝ) (n i : ℕ) :
    q s n i = Slack.r s (24 * ell n * i) := by
  rw [q, Slack.r, show 24 * ell n * i = 2 * (ell n * (12 * i)) by ring,
    pow_mul (Real.sqrt 2), Real.sq_sqrt (by norm_num), pow_mul (2 : ℝ), N_eq,
    Nat.cast_pow, Nat.cast_ofNat, mul_comm]

theorem q_succ (s : ℝ) (n i : ℕ) :
    q s n (i + 1) = q s n i * (N n : ℝ) ^ 12 := by
  rw [q, q, Nat.mul_succ, pow_add, mul_assoc]

theorem r_succ (s : ℝ) (n i : ℕ) :
    r s n (i + 1) = q s n i * (N n : ℝ) ^ 8 := by
  rw [r, q_succ, div_eq_iff (pow_ne_zero 4 (cast_N_pos n).ne')]
  ring

theorem r_le_q (hs : 0 < s) (n i : ℕ) : r s n i ≤ q s n i :=
  div_le_self (q_pos hs n i).le (one_le_pow₀ (one_le_N n))

theorem q_le_w (hs : 0 < s) (n i : ℕ) : q s n i ≤ w s n i :=
  le_mul_of_one_le_left (q_pos hs n i).le (one_le_pow₀ (one_le_N n))

theorem w_le_upper (hn : 0 < n) (hs : 0 < s) (i : ℕ) : w s n i ≤ upper s n i :=
  le_mul_of_one_le_left (w_pos hs n i).le (by exact_mod_cast (show 1 ≤ n from hn))

theorem r_le_upper (hn : 0 < n) (hs : 0 < s) (i : ℕ) : r s n i ≤ upper s n i :=
  (r_le_q hs n i).trans ((q_le_w hs n i).trans (w_le_upper hn hs i))

/-- The factor n is paid for by just one of the six spare powers of N. -/
theorem separated (hs : 0 < s) (n i : ℕ) : upper s n i ≤ r s n (i + 1) := by
  have hn : (n : ℝ) ≤ N n := by
    exact_mod_cast (show n ≤ N n from (by omega : n ≤ 2 * n).trans (two_mul_le_N n))
  rw [upper, w, r_succ, ← mul_assoc, mul_comm (q s n i)]
  apply mul_le_mul_of_nonneg_right _ (q_pos hs n i).le
  calc
    (n : ℝ) * (N n : ℝ) ^ 2 ≤ (N n : ℝ) * (N n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hn (sq_nonneg _)
    _ = (N n : ℝ) ^ 3 := by ring
    _ ≤ _ := pow_le_pow_right₀ (one_le_N n) (by decide : 3 ≤ 8)

/-- The stronger factor four also handles the first column of the next suffix. -/
theorem four_mul_le_r (hn : 0 < n) (hs : 0 < s) (hi : 1 ≤ i) :
    4 * (n : ℝ) * s ≤ r s n i := by
  have hn' : 2 * (n : ℝ) ≤ N n := by exact_mod_cast two_mul_le_N n
  have h₂ : (2 : ℝ) ≤ N n := by
    exact_mod_cast (show 2 ≤ N n from (by omega : 2 ≤ 2 * n).trans (two_mul_le_N n))
  have hpow : 4 * (n : ℝ) ≤ (N n : ℝ) ^ 8 := by
    calc
      4 * (n : ℝ) = 2 * (2 * (n : ℝ)) := by ring
      _ ≤ (N n : ℝ) * N n := mul_le_mul h₂ hn' (by positivity) (cast_N_pos n).le
      _ = (N n : ℝ) ^ 2 := (sq _).symm
      _ ≤ _ := pow_le_pow_right₀ (one_le_N n) (by decide : 2 ≤ 8)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  rw [r_succ, mul_comm (q s n j)]
  exact mul_le_mul hpow (le_mul_of_one_le_right hs.le (one_le_pow₀ (one_le_N n)))
    hs.le (pow_nonneg (cast_N_pos n).le _)

theorem base_le_r (hn : 0 < n) (hs : 0 < s) (hi : 1 ≤ i) :
    (n : ℝ) * s ≤ r s n i := by
  apply le_trans _ (four_mul_le_r hn hs hi)
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

theorem cast_qSq (hsq : (sSq : ℝ) = s ^ 2) (n i : ℕ) :
    (qSq sSq n i : ℝ) = q s n i ^ 2 := by
  have hs : 0 ≤ sSq := Rat.cast_nonneg (K := ℝ) |>.mp (hsq.symm ▸ sq_nonneg s)
  rw [qSq, natPower, rescale_eq hs _ _ (by decide)]
  push_cast
  rw [hsq, q, mul_pow, ← pow_mul, show 12 * i * 2 = 24 * i by ring, div_one]

theorem cast_rSq (hsq : (sSq : ℝ) = s ^ 2) (n i : ℕ) :
    (rSq sSq n i : ℝ) = r s n i ^ 2 := by
  have hs : 0 ≤ sSq := Rat.cast_nonneg (K := ℝ) |>.mp (hsq.symm ▸ sq_nonneg s)
  rw [rSq, natPower, natPower, rescale_eq hs _ _ (pow_pos (N_pos n) _)]
  push_cast
  rw [hsq, r, div_pow, q, mul_pow, ← pow_mul, ← pow_mul,
    show 12 * i * 2 = 24 * i by ring, show 4 * 2 = 8 from rfl]

theorem cast_wSq (hsq : (sSq : ℝ) = s ^ 2) (n i : ℕ) :
    (wSq sSq n i : ℝ) = w s n i ^ 2 := by
  have hs : 0 ≤ sSq := Rat.cast_nonneg (K := ℝ) |>.mp (hsq.symm ▸ sq_nonneg s)
  rw [wSq, natPower, natPower, rescale_eq hs _ _ (by decide)]
  push_cast
  rw [hsq, w, q, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
    show 12 * i * 2 = 24 * i by ring]
  ring

end

end CVPRelease.Pick
