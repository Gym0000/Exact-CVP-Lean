import ExactCVP.ReleaseScalarBoundsArithmetic

/-!
# Dyadic precision and the entire scalar rejection tape

The attempt count and the coin length depend only on the precision. The
width contributes through the logarithm of the count of legal indices.
-/

namespace CVPRelease.ScalarBounds

open GDD.Sampling

/-- The exact cap, with the absolute coefficient evaluated. -/
def attempts (p : ℕ) : ℕ := 774840978 * Nat.pow (p + 3) 2

/-- Coin length without constructing the tolerance, its inverse, or the
possibly large integer inside the ceiling logarithm. -/
def coinBits (p : ℕ) : ℕ := p + 5 + bits (attempts p - 1)

/-- Polynomial upper bound on the fair bits reserved by the fixed-length law. -/
def tapeBound (w p : ℕ) : ℕ := attempts p * (w + 4 * p + 42)

theorem attempts_eq (p : ℕ) : attempts p = (18 * 3 ^ 16) * (p + 3) ^ 2 := by
  rfl

theorem attempts_pos (p : ℕ) : 0 < attempts p := by
  rw [attempts_eq]
  positivity

theorem dyadic_pos (p : ℕ) : 0 < (1 / 2 ^ p : ℚ) := by positivity

theorem dyadic_bits (p : ℕ) : ratBits (1 / 2 ^ p) = p + 1 := by
  rw [ratBits, bits_eq_size, bits_eq_size, one_div, Rat.num_inv, Rat.den_inv,
    Rat.num_pow, Rat.den_pow]
  norm_num [Int.sign_eq_one_of_pos, Nat.size_pow, show (0 : ℤ) < 2 ^ p by positivity,
    show (2 : ℤ) ^ p ≠ 0 by positivity, Int.natAbs_pow]

theorem tail_ceil_eq (p : ℕ) : ⌈(4 : ℚ) / (1 / 2 ^ p)⌉₊ = 2 ^ (p + 2) := by
  have h : (4 : ℚ) / (1 / 2 ^ p) = ((2 ^ (p + 2) : ℕ) : ℚ) := by
    push_cast
    rw [one_div, div_inv_eq_mul, pow_add]
    ring
  rw [h, Nat.ceil_natCast]

theorem scalarBudgetT_eq (p : ℕ) : scalarBudgetT (1 / 2 ^ p) = p + 3 := by
  rw [scalarBudgetT, tail_ceil_eq, Nat.clog_pow 2 _ (by decide)]
  omega

theorem scalarBudgetJ_dyadic (p : ℕ) :
    scalarBudgetJ (scalarBudgetT (1 / 2 ^ p)) = attempts p := by
  rw [scalarBudgetT_eq, scalarBudgetJ_eq, attempts_eq]

theorem coin_ceil_eq (p : ℕ) :
    ⌈4 * (scalarBudgetJ (scalarBudgetT (1 / 2 ^ p)) : ℚ) / (1 / 2 ^ p)⌉₊ =
      attempts p * 2 ^ (p + 2) := by
  rw [scalarBudgetJ_dyadic]
  have h : 4 * (attempts p : ℚ) / (1 / 2 ^ p) = ((attempts p * 2 ^ (p + 2) : ℕ) : ℚ) := by
    push_cast
    rw [one_div, div_inv_eq_mul, pow_add]
    ring
  rw [h, Nat.ceil_natCast]

theorem clog_two_mul_pow {n : ℕ} (hn : 0 < n) (e : ℕ) :
    Nat.clog 2 (n * 2 ^ e) = Nat.clog 2 n + e := by
  have h₂ : 1 < 2 := by decide
  have he : 0 < 2 ^ e := by positivity
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.clog_le_iff_le_pow h₂]
  constructor
  · intro hk
    have hek := (Nat.pow_le_pow_iff_right h₂).mp ((Nat.le_mul_of_pos_left _ hn).trans hk)
    have hpow : 2 ^ k = 2 ^ (k - e) * 2 ^ e := by rw [← pow_add, Nat.sub_add_cancel hek]
    rw [hpow] at hk
    have := Nat.clog_le_of_le_pow (Nat.le_of_mul_le_mul_right hk he)
    omega
  · intro hk
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_pow_clog h₂ n)

theorem scalarBudgetCoinBits_eq (p : ℕ) : scalarBudgetCoinBits (1 / 2 ^ p) = coinBits p := by
  rw [scalarBudgetCoinBits, coin_ceil_eq, clog_two_mul_pow (attempts_pos p),
    clog_two_eq_size, coinBits, bits_eq_size]
  omega

theorem tail_le_pow {p : ℕ} (hp : 1 ≤ p) : p + 3 ≤ 2 ^ (p + 1) := by
  have h : p < 2 ^ p := Nat.lt_two_pow_self
  rw [pow_succ]
  omega

theorem attempts_size {p : ℕ} (hp : 1 ≤ p) : (attempts p).size ≤ 2 * p + 32 := by
  rw [Nat.size_le, attempts_eq]
  calc
    _ < 2 ^ 30 * (p + 3) ^ 2 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ ≤ 2 ^ 30 * (2 ^ (p + 1)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (tail_le_pow hp) _)
    _ = _ := by rw [← pow_mul, ← pow_add, show 30 + (p + 1) * 2 = 2 * p + 32 by omega]

theorem scalarBudgetCoinBits_le {p : ℕ} (hp : 1 ≤ p) :
    scalarBudgetCoinBits (1 / 2 ^ p) ≤ 3 * p + 37 := by
  rw [scalarBudgetCoinBits_eq, coinBits, bits_eq_size]
  have := (Nat.size_le_size (Nat.sub_le (attempts p) 1)).trans (attempts_size hp)
  omega

theorem coin_ceil_size {p : ℕ} (hp : 1 ≤ p) :
    ⌈4 * (scalarBudgetJ (scalarBudgetT (1 / 2 ^ p)) : ℚ) / (1 / 2 ^ p)⌉₊.size ≤
      3 * p + 34 := by
  rw [coin_ceil_eq, ← Nat.shiftLeft_eq_mul_pow, Nat.size_shiftLeft (attempts_pos p).ne']
  have := attempts_size hp
  omega

/-- The integer radius may itself be very large. Its magnitude length is linear. -/
theorem radius_le_pow {q : ℚ} {w p : ℕ} (hq : 0 < q) (hw : ratBits q ≤ w) (hp : 1 ≤ p) :
    scalarRadius (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)) ≤
      2 ^ ((w + 1) / 2 + p + 3) := by
  rw [scalarBudgetT_eq, scalarRadius_eq]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (scalarCeilWidth_le hq hw)) (tail_le_pow hp)).trans ?_
  rw [show 4 = 2 ^ 2 by decide, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem radius_size {q : ℚ} {w p : ℕ} (hq : 0 < q) (hw : ratBits q ≤ w) (hp : 1 ≤ p) :
    (scalarRadius (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p))).size ≤
      (w + 1) / 2 + p + 4 := by
  have h := Nat.size_le_size (radius_le_pow hq hw hp)
  rwa [Nat.size_pow] at h

theorem count_size (d : ScalarDomain) {q : ℚ} {w p : ℕ} (hq : 0 < q)
    (hw : ratBits q ≤ w) (hp : 1 ≤ p) :
    (scalarWindowCount d (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p))).size ≤
      (w + 1) / 2 + p + 5 := by
  rw [Nat.size_le]
  refine (scalarWindowCount_le _ _ _).trans_lt ?_
  have hr := radius_le_pow hq hw hp
  have h : 0 < 2 ^ ((w + 1) / 2 + p + 3) := by positivity
  rw [pow_succ, pow_succ]
  omega

theorem scalarIndexBits_le (d : ScalarDomain) {q : ℚ} {w p : ℕ} (hq : 0 < q)
    (hw : ratBits q ≤ w) (hp : 1 ≤ p) :
    scalarIndexBits d (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)) ≤
      (w + 1) / 2 + p + 5 := by
  rw [scalarIndexBits, clog_two_eq_size]
  exact (Nat.size_le_size (Nat.sub_le _ _)).trans (count_size d hq hw hp)

/-- A caller choosing a different coin width pays for every block in full. -/
theorem tape_le_of_coinBits (d : ScalarDomain) {q : ℚ} {w p : ℕ} (hq : 0 < q)
    (hw : ratBits q ≤ w) (hp : 1 ≤ p) (h : ℕ) :
    scalarBudgetJ (scalarBudgetT (1 / 2 ^ p)) *
      (scalarIndexBits d (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)) + h) ≤
      attempts p * ((w + 1) / 2 + p + 5 + h) := by
  rw [scalarBudgetJ_dyadic]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (scalarIndexBits_le d hq hw hp) h)

/-- A cubic polynomial for the full tape, including rejected indices and timeout. -/
theorem tape_le (d : ScalarDomain) {q : ℚ} {w p : ℕ} (hq : 0 < q)
    (hw : ratBits q ≤ w) (hp : 1 ≤ p) :
    scalarBudgetJ (scalarBudgetT (1 / 2 ^ p)) *
      (scalarIndexBits d (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)) +
        scalarBudgetCoinBits (1 / 2 ^ p)) ≤ tapeBound w p := by
  refine (tape_le_of_coinBits d hq hw hp _).trans (Nat.mul_le_mul_left _ ?_)
  have := scalarBudgetCoinBits_le hp
  omega

theorem tapeBound_eq (w p : ℕ) :
    tapeBound w p = (18 * 3 ^ 16) * (p + 3) ^ 2 * (w + 4 * p + 42) := by
  rw [tapeBound, attempts_eq]

end CVPRelease.ScalarBounds
