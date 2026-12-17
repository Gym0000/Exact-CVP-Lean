import ExactCVP.ReleaseAtanSize

/-!
# Widths of the integer registers and temporary products

`AtanFits` refers directly to the five projections of a state. `StepFits`
also bounds every proper product used to form the next state. `ProductsFit`
covers the two possible orders of scaling and cross multiplication in the
final Machin combination.
-/

namespace CVPRelease.AtanProof

open Series

/-- Signed width available to each register at precision `j`. -/
def registerBudget (j : ℕ) : ℕ := 4096 * Nat.pow (j + 2) 2

theorem registerBudget_eq (j : ℕ) : registerBudget j = 4096 * (j + 2) ^ 2 := rfl

/-- All five registers of an unreduced state, including a sign bit for each. -/
structure AtanFits (a : Atan) (w : ℕ) : Prop where
  num : signedBits a.num ≤ w
  den : signedBits a.den ≤ w
  power : signedBits a.power ≤ w
  odd : signedBits a.odd ≤ w
  sign : signedBits a.sign ≤ w

/-- All operands, intermediate products and results of `Atan.step`.
The five fields of `output` include the sum, the two product updates,
the incremented odd factor, and the negated sign. -/
structure StepFits (c : ℤ) (a : Atan) (w : ℕ) : Prop where
  input : AtanFits a w
  base : signedBits c ≤ w
  square : signedBits (c * c) ≤ w
  factor : signedBits (a.odd * a.power) ≤ w
  scaledNum : signedBits (a.num * (a.odd * a.power)) ≤ w
  signedDen : signedBits (a.sign * a.den) ≤ w
  output : AtanFits (a.step c) w

/-- The two scaled numerators, cross products, subtraction and denominator
product in `piRatio`. The unscaled cross products are also bounded. -/
structure ProductsFit (a b : Atan) (w : ℕ) : Prop where
  scaleLeft : signedBits (16 * a.num) ≤ w
  scaleRight : signedBits (4 * b.num) ≤ w
  crossLeft : signedBits (a.num * b.den) ≤ w
  crossRight : signedBits (b.num * a.den) ≤ w
  left : signedBits (16 * a.num * b.den) ≤ w
  right : signedBits (4 * b.num * a.den) ≤ w
  num : signedBits (16 * a.num * b.den - 4 * b.num * a.den) ≤ w
  den : signedBits (a.den * b.den) ≤ w

variable {a b : Atan} {w W i j : ℕ} {c : ℤ}

theorem AtanFits.mono (h : AtanFits a w) (hw : w ≤ W) : AtanFits a W :=
  ⟨h.num.trans hw, h.den.trans hw, h.power.trans hw, h.odd.trans hw, h.sign.trans hw⟩

/-- Form for callers selecting a register from the five stored integers. -/
theorem AtanFits.field (h : AtanFits a w) {z : ℤ}
    (hz : z ∈ [a.num, a.den, a.power, a.odd, a.sign]) : z.natAbs.size + 1 ≤ w := by
  rw [← signedBits_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact h.num
  · exact h.den
  · exact h.power
  · exact h.odd
  · exact h.sign

theorem AtanGrowth.fits (h : AtanGrowth a i) : AtanFits a (16 * (i + 1) ^ 2) := by
  have hp : 18 * i + 9 ≤ 16 * (i + 1) ^ 2 := by nlinarith
  exact ⟨h.num, h.den, h.power.trans hp, h.odd.trans (by omega), h.sign.trans (by omega)⟩

/-- A step takes products of at most three input values, then adds once. -/
theorem AtanFits.step (h : AtanFits a w) (hc : signedBits c ≤ w)
    (hw : 3 ≤ w) (hW : 3 * w + 1 ≤ W) : StepFits c a W := by
  have hs := signedBits_mul_le hc hc
  have ht := signedBits_mul_le h.odd h.power
  have hn := signedBits_mul_le h.num ht
  have hd := signedBits_mul_le h.sign h.den
  refine ⟨h.mono (by omega), hc.trans (by omega), hs.trans (by omega), ht.trans (by omega),
    hn.trans (by omega), hd.trans (by omega), ?_⟩
  constructor
  · exact (signedBits_add_le hn hd).trans (by omega)
  · exact (signedBits_mul_le h.den ht).trans (by omega)
  · exact (signedBits_mul_le h.power hs).trans (by omega)
  · exact (signedBits_add_le h.odd (by decide : signedBits 2 ≤ 3)).trans (by omega)
  · change signedBits (-a.sign) ≤ W
    rw [signedBits_neg]
    exact h.sign.trans (by omega)

/-- Scaling by 16 uses at most six signed bits for the constant. -/
theorem AtanFits.products (ha : AtanFits a w) (hb : AtanFits b w)
    (hW : 2 * w + 7 ≤ W) : ProductsFit a b W := by
  have hl := signedBits_mul_le (by decide : signedBits 16 ≤ 6) ha.num
  have hr := signedBits_mul_le (by decide : signedBits 4 ≤ 4) hb.num
  have hleft := signedBits_mul_le hl hb.den
  have hright := signedBits_mul_le hr ha.den
  exact ⟨hl.trans (by omega), hr.trans (by omega),
    (signedBits_mul_le ha.num hb.den).trans (by omega),
    (signedBits_mul_le hb.num ha.den).trans (by omega),
    hleft.trans (by omega), hright.trans (by omega),
    (signedBits_sub_le hleft hright).trans (by omega),
    (signedBits_mul_le ha.den hb.den).trans (by omega)⟩

/-- A tighter bound on the states leaves room to multiply their fields. -/
theorem atan_state_bits (hc : 1 ≤ c) (hc' : c ≤ 239) (hi : i ≤ 2 * (j + 1) + 1) :
    AtanFits (atan c i) (64 * (j + 2) ^ 2) := by
  apply (atan_growth (signedBits_base hc hc') i).fits.mono
  calc
    16 * (i + 1) ^ 2 ≤ 16 * (2 * (j + 2)) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    _ = 64 * (j + 2) ^ 2 := by ring

/-- Uniform signed register interface, including the initial and terminal states. -/
theorem atan_register_bits (hc : 1 ≤ c) (hc' : c ≤ 239) (hi : i ≤ 2 * (j + 1) + 1) :
    AtanFits (atan c i) (4096 * (j + 2) ^ 2) :=
  (atan_state_bits hc hc' hi).mono (Nat.mul_le_mul_right _ (by decide))

/-- Direct magnitude-and-sign bound for any one of the actual register contents. -/
theorem atan_field_bits (hc : 1 ≤ c) (hc' : c ≤ 239) (hi : i ≤ 2 * (j + 1) + 1) :
    let a := atan c i
    ∀ z ∈ [a.num, a.den, a.power, a.odd, a.sign], z.natAbs.size + 1 ≤ 4096 * (j + 2) ^ 2 :=
  fun _ hz => (atan_register_bits hc hc' hi).field hz

private theorem state_room (j : ℕ) : 9 ≤ 64 * (j + 2) ^ 2 := by
  have h : 0 < (j + 2) ^ 2 := by positivity
  omega

/-- Every temporary also fits, even for one step starting at the last allowed index. -/
theorem atan_step_bits (hc : 1 ≤ c) (hc' : c ≤ 239) (hi : i ≤ 2 * (j + 1) + 1) :
    StepFits c (atan c i) (registerBudget j) := by
  have h := state_room j
  exact (atan_state_bits hc hc' hi).step ((signedBits_base hc hc').trans h)
    (by omega) (by rw [registerBudget_eq]; omega)

/-- Includes `j`, `j+1`, both stopping indices and any nonnegative remaining count. -/
theorem loop_counter_bits (hi : i ≤ 2 * (j + 1) + 1) :
    signedBits (i : ℤ) ≤ registerBudget j := by
  have h : i.size ≤ i := Nat.size_le.mpr i.lt_two_pow_self
  rw [signedBits_eq]
  change i.size + 1 ≤ 4096 * (j + 2) ^ 2
  nlinarith

/-- All final products at the two actual stopping indices. -/
theorem piRatio_products (j : ℕ) :
    ProductsFit (atan 5 (2 * (j + 1))) (atan 239 (2 * (j + 1) + 1)) (registerBudget j) := by
  have ha := atan_state_bits (c := 5) (by decide) (by decide) (Nat.le_succ (2 * (j + 1)))
  have hb := atan_state_bits (c := 239) (j := j) (by decide) (by decide) le_rfl
  have h := state_room j
  exact ha.products hb (by rw [registerBudget_eq]; omega)

/-- Direct bounds on the returned integer pair, including both sign bits. -/
theorem piRatio_bits (j : ℕ) :
    signedBits (piRatio j).1 ≤ registerBudget j ∧
    signedBits (piRatio j).2 ≤ registerBudget j :=
  ⟨(piRatio_products j).num, (piRatio_products j).den⟩

end CVPRelease.AtanProof
