import ExactCVP.ReleaseVoteRateFinite

/-!
# A polynomial on the original, unpadded side

Use the time inequality only at the side chosen for this height. The
integer degree bounds the dilation exponent and the width of guest time.
For every nonnegative saving the same degree three suffices.
-/

namespace CVPRelease.VoteRate

open LinftySVP.Algorithm CVP.Checks.AVW.Minimum
open VoteEnter (guestCharge charge window capacity)
open TilePrice (heightBound dilation)

/-- The six size inputs are bounded using the edge width `w`, original
side width `s`, bank and PC widths `f,c`, and guest text length `n`. -/
def paddedSize (d K w s f c n : ℕ) : ℕ :=
  inputSize (heightBound w s) f c n (K + d*(w+3+s)) (w+3+s)

/-- Outside the width bound, only guest work is multiplied by `K`. Entry
and wire terms pay a square of the dilation. -/
def paddedFactor (d K w s f c n : ℕ) : ℕ :=
  let u := paddedSize d K w s f c n
  coefficient u * Nat.pow (dilation w) 2 + workFactor u * (K * Nat.pow (dilation w) d)

/-- Explicit natural polynomial for the subcubic solver hypothesis. -/
def paddedCoefficient (K w s f c n : ℕ) : ℕ :=
  paddedFactor 3 K w s f c n

variable {N h P w d K F p t : ℕ} {δ θ : ℝ} {T : ℕ → ℕ}

/-- From a real rate at one side to a binary width, including `K = 0`
and negative exponents. -/
theorem time_bits (hp : 2 ≤ P) (hd : 3 - δ ≤ (d : ℝ))
    (rate : (t : ℝ) ≤ K * (P : ℝ) ^ (3 - δ)) :
    addressBits t ≤ K + d*P.size := by
  have one : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have cap : t ≤ K * P^d := by
    have ub := rate.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le one hd) (Nat.cast_nonneg K))
    rw [Real.rpow_natCast] at ub
    exact_mod_cast ub
  apply Nat.size_le.mpr
  rw [pow_add, Nat.mul_comm d, pow_mul]
  exact cap.trans_lt ((Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.lt_size_self P).le d)).trans_lt
    (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)))

theorem padded_size_le (F pc n : ℕ) (hN : 0 < N) (hh : h ≤ heightBound w N.size)
    (hd : 3 - δ ≤ (d : ℝ)) (rate : (t : ℝ) ≤ K * (padSize N h : ℝ) ^ (3 - δ)) :
    inputSize h (addressBits F) (addressBits pc) n (addressBits t) (padSize N h).size ≤
      paddedSize d K w N.size (addressBits F) (addressBits pc) n := by
  have size := TilePrice.padSize_size_le hN hh
  have bits := time_bits (padSize_spec N h).2.1 hd rate
  have mul := Nat.mul_le_mul_left d size
  unfold paddedSize inputSize
  omega

/-- Enlarge the exponent at the actual side before enlarging the base.
Both the dilation and the original side then have their own exponents. -/
theorem scaled_power_le {D : ℕ} {e r : ℝ} (hp : 2 ≤ P) (hN : 0 < N) (hD : 0 < D)
    (cap : P ≤ D*N) (hd : e ≤ (d : ℝ)) (he : e ≤ r) (hr : 0 ≤ r) :
    (P : ℝ)^e ≤ (↑(D^d : ℕ) : ℝ) * (N : ℝ)^r := by
  have p1 : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hN)
  have d1 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D from hD)
  have bound : (P : ℝ) ≤ (D : ℝ)*N := by exact_mod_cast cap
  let a := min (d : ℝ) r
  have nonneg : 0 ≤ a := le_min (Nat.cast_nonneg _) hr
  calc
    _ ≤ (P : ℝ)^a := Real.rpow_le_rpow_of_exponent_le p1 (le_min hd he)
    _ ≤ ((D : ℝ)*N)^a := Real.rpow_le_rpow (by positivity) bound nonneg
    _ = (D : ℝ)^a * (N : ℝ)^a := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ _ := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le d1 (min_le_left ..))
        (Real.rpow_le_rpow_of_exponent_le n1 (min_le_right ..)) (by positivity) (by positivity)

private theorem weighted_le (a b : ℕ) {x y X Y : ℕ} {R : ℝ}
    (hx : (x : ℝ) ≤ X * R) (hy : (y : ℝ) ≤ Y * R) :
    (↑(a*x + b*y : ℕ) : ℝ) ≤ (↑(a*X + b*Y : ℕ) : ℝ) * R := by
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    add_mul, mul_assoc, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _))

/-- Pointwise form with no sign restriction on the two savings.
Any fixed natural upper bound on `3 - δ` can serve as the degree. -/
theorem padded_rate_of_degree (Z : Program) (pc : ℕ)
    (rate : (T (padSize N h) : ℝ) ≤ K * (padSize N h : ℝ) ^ (3 - δ))
    (hd : 3 - δ ≤ (d : ℝ)) (hle : θ ≤ min δ 1)
    (hN : 0 < N) (hh : h ≤ heightBound w N.size) (room : p + capacity (padSize N h) ≤ F) :
    let P := padSize N h
    let g := guestCharge Z T (Signed.precision h) F p pc P
    let e := charge (window h P p) pc P
    let C := paddedFactor d K w N.size (addressBits F) (addressBits pc) Z.length
    (↑(g.time + e.time) : ℝ) ≤ C * (N : ℝ) ^ (3 - θ) ∧
    (↑(g.ticks + e.ticks) : ℝ) ≤ C * (N : ℝ) ^ (3 - θ) := by
  intro P g e C
  let u := paddedSize d K w N.size (addressBits F) (addressBits pc) Z.length
  have hp : 2 ≤ P := (padSize_spec N h).2.1
  obtain ⟨ticks, time⟩ := finite_split (Z := Z) (T := T) hp room
    (padded_size_le F pc Z.length hN hh hd rate)
  obtain ⟨save, one⟩ := le_min_iff.mp hle
  have hD : 0 < dilation w := by unfold dilation; omega
  have cap : P ≤ dilation w * N := (TilePrice.padSize_lt hN hh).le
  have sq : (↑(P^2 : ℕ) : ℝ) ≤ (↑(dilation w ^ 2 : ℕ) : ℝ) * (N : ℝ) ^ (3 - θ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact scaled_power_le hp hN hD cap le_rfl (by norm_num; linarith) (by linarith)
  have work : (T P : ℝ) ≤ (↑(K * dilation w ^ d : ℕ) : ℝ) * (N : ℝ) ^ (3 - θ) := by
    rw [Nat.cast_mul, mul_assoc]
    exact rate.trans (mul_le_mul_of_nonneg_left
      (scaled_power_le hp hN hD cap hd (sub_le_sub_left save 3) (by linarith)) (Nat.cast_nonneg K))
  have bound : (↑(g.time + e.time) : ℝ) ≤ C * (N : ℝ) ^ (3 - θ) := by
    exact (Nat.cast_le.mpr time).trans (weighted_le (coefficient u) (workFactor u) sq work)
  exact ⟨bound, (Nat.cast_le.mpr ticks).trans bound⟩

/-- Uniform in height, with the same hypotheses on the padded side as
`TilePrice.padded_rate`. Both bounds are on the original side `N`. -/
theorem padded_rate (Z : Program) (pc : ℕ)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (hθ : 0 < θ) (hle : θ ≤ min δ 1)
    (hN : 0 < N) (hh : h ≤ heightBound w N.size) (room : p + capacity (padSize N h) ≤ F) :
    let P := padSize N h
    let g := guestCharge Z T (Signed.precision h) F p pc P
    let e := charge (window h P p) pc P
    let C := paddedCoefficient K w N.size (addressBits F) (addressBits pc) Z.length
    (↑(g.time + e.time) : ℝ) ≤ C * (N : ℝ) ^ (3 - θ) ∧
    (↑(g.ticks + e.ticks) : ℝ) ≤ C * (N : ℝ) ^ (3 - θ) := by
  have pos := hθ.trans_le (le_min_iff.mp hle).1
  exact padded_rate_of_degree (d := 3) (T := T) Z pc (rate _ (padSize_spec N h).2.1)
    (by norm_num; exact pos.le) hle hN hh room

#print axioms paddedSize
#print axioms paddedFactor
#print axioms paddedCoefficient
#print axioms time_bits
#print axioms padded_size_le
#print axioms scaled_power_le
#print axioms weighted_le
#print axioms padded_rate_of_degree
#print axioms padded_rate

end CVPRelease.VoteRate
