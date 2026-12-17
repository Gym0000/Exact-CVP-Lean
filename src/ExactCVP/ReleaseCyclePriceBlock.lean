import ExactCVP.ReleaseCyclePriceUniform

/-!
# Integer fuel for a scheduled block

For saving `1/d` the exponent of two is rounded up using natural
division. This costs at most a factor of two, including small ranks.
The charge can be computed before the height, table addresses and wire
pointer are known. It also accepts upper bounds on both address widths.
-/

namespace CVPRelease.CyclePrice

open LinftySVP.Algorithm CVP.Checks.AVW.Minimum CVP.Parameters

/-- The arguments `f` and `c` are upper bounds on the bank and PC widths.
The physical guest text has length `len`. -/
def blockCharge (K w n f c len d : ℕ) : ℕ :=
  coefficient K w (block n + 1) f c len *
    Nat.pow 2 (3 * block n - block n / d)

theorem coefficient_mono {K K' w w' s s' f f' c c' len len' : ℕ}
    (hk : K ≤ K') (hw : w ≤ w') (hs : s ≤ s') (hf : f ≤ f') (hc : c ≤ c') (hl : len ≤ len') :
    coefficient K w s f c len ≤ coefficient K' w' s' f' c' len' := by
  simp only [coefficient_eq]
  gcongr

/-- Round only the power of two. The exponent is exactly integral
when the divisor divides the block dimension. -/
theorem power_round (m : ℕ) {d : ℕ} (hd : 0 < d) :
    let x := ((2^m : ℕ) : ℝ) ^ (3 - 1/(d:ℝ))
    let y := ((2^(3*m-m/d) : ℕ) : ℝ)
    x ≤ y ∧ y ≤ 2*x := by
  have sub : m/d ≤ 3*m := (Nat.div_le_self ..).trans (by omega)
  obtain ⟨lo, hi⟩ := div_bounds m d hd
  have two : (2:ℝ) = expTwo 1 := by rw [expTwo, Real.rpow_one]
  dsimp only
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    Nat.cast_pow, Nat.cast_ofNat, ← expTwo_sub sub]
  change expTwo _ ≤ _ ∧ _ ≤ 2 * expTwo _
  rw [two, ← expTwo_add, Nat.cast_mul, Nat.cast_ofNat]
  constructor <;> apply expTwo_le <;> linarith only [lo, hi]

/-- The charge is a natural upper bound for the real expression, within
a factor of two. This estimate needs no program or layout. -/
theorem blockCharge_bounds (K w n f c len : ℕ) {d : ℕ} (hd : 0 < d) :
    let R := (coefficient K w (block n + 1) f c len : ℝ) *
      ((2 ^ block n : ℕ) : ℝ) ^ (3 - 1/(d:ℝ))
    R ≤ blockCharge K w n f c len d ∧ (blockCharge K w n f c len d : ℝ) ≤ 2*R := by
  intro R
  obtain ⟨lower, upper⟩ := power_round (block n) hd
  rw [blockCharge, Nat.cast_mul]
  exact ⟨mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg _),
    (mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg _)).trans_eq (mul_left_comm ..)⟩

/-- One fuel and time allowance for every admissible height and layout
inside the given widths. The charge never evaluates the solver. -/
theorem blockCharge_fits {K w n f c d pc h base dst p F : ℕ} {T : ℕ → ℕ} {δ : ℝ}
    (Z : Program) (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (hd : 0 < d) (hle : 1/(d:ℝ) ≤ min δ 1)
    (hf : addressBits F ≤ f) (hc : addressBits pc ≤ c)
    (hh : h ≤ TilePrice.heightBound w (block n + 1))
    (room : VoteEnter.Layout (2 ^ block n) (padSize (2 ^ block n) h) base dst p F) :
    let b := blockCharge K w n f c Z.length d
    (Cycle.cap Z pc (2 ^ block n) h base p F T).fits ⟨b, b⟩ := by
  have height : h ≤ TilePrice.heightBound w (2 ^ block n : ℕ).size := by
    rw [Nat.size_pow]
    exact hh
  have both := padded_rate Z pc rate (by positivity : 0 < 1/(d:ℝ)) hle
    (Nat.two_pow_pos (block n)) height room
  rw [Nat.size_pow] at both
  have mono := coefficient_mono (K := K) (w := w) (s := block n + 1) (len := Z.length)
    le_rfl le_rfl le_rfl hf hc le_rfl
  have bound := (blockCharge_bounds K w n f c Z.length hd).1
  have price := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr mono)
    (by positivity : 0 ≤ ((2 ^ block n : ℕ) : ℝ) ^ (3 - 1/(d:ℝ)))).trans bound
  exact ⟨Nat.cast_le.mp (both.2.trans price), Nat.cast_le.mp (both.1.trans price)⟩

/-- The uniform rate holds for the computable integer allowance itself. -/
theorem blockCharge_rate {w f c : Cost} (K len : ℕ) {d : ℕ} (hd : 0 < d)
    (hw : HasRate w 0) (hf : HasRate f 0) (hc : HasRate c 0) :
    HasRate (fun n L => blockCharge K (w n L) n (f n L) (c n L) len d)
      ((3-1/(d:ℝ))/10) := by
  have bits : HasRate (fun n _ => block n + 1) 0 :=
    (LinkRate.rank_rate.add constant_one).mono fun n _ => Nat.add_le_add_right
      (Nat.div_le_self n 10) 1
  have poly := coefficient_rate (LinkRate.const_rate K) hw bits hf hc (LinkRate.const_rate len)
  have one : (1:ℝ) ≤ d := by exact_mod_cast hd
  have exp : 0 < 3-1/(d:ℝ) := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) one
    linarith
  rw [show (3-1/(d:ℝ))/10 = (3-1/(d:ℝ))*(1/10) by ring]
  refine VoteRate.rate_of_scaled_power (LinkRate.scale_rate 2 poly) block_side_rate exp ?_
  intro n L
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  exact (blockCharge_bounds K (w n L) n (f n L) (c n L) len hd).2

#print axioms blockCharge
#print axioms coefficient_mono
#print axioms power_round
#print axioms blockCharge_bounds
#print axioms blockCharge_fits
#print axioms blockCharge_rate

end CVPRelease.CyclePrice
