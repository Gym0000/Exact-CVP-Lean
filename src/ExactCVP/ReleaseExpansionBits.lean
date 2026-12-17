import ExactCVP.ReleaseExpansionInvariant
import ExactCVP.ReleaseExpansionRound

/-!
# Bit bounds for the expansion and rounding loops

All bounds count magnitude bits, i.e. `z.natAbs.size` for an integer register
`z`. For a loop ending at `k`, the same per-step allowance applies from
iteration zero through the update out of state `k`, inclusive.
-/

namespace CVPRelease.Expansion

open Series

variable {b c w k i : ℕ} {x y u v : ℤ} {a : ExpSum}

/-- Product estimate for signed registers, including zero operands. -/
theorem mul_bits (hx : x.natAbs.size ≤ b) (hy : y.natAbs.size ≤ c) :
    (x * y).natAbs.size ≤ b + c := by
  apply Nat.size_le.mpr
  rw [Int.natAbs_mul, pow_add]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.size_le.mp hx).le)
    (Nat.mul_lt_mul_of_pos_left (Nat.size_le.mp hy) (by positivity))

/-- One extra bit suffices for addition at a common width. -/
theorem add_bits (hx : x.natAbs.size ≤ b) (hy : y.natAbs.size ≤ b) :
    (x + y).natAbs.size ≤ b + 1 := by
  apply Nat.size_le.mpr
  rw [pow_succ, mul_two]
  exact lt_of_le_of_lt (Int.natAbs_add_le x y)
    (Nat.add_lt_add (Nat.size_le.mp hx) (Nat.size_le.mp hy))

/-- All four persistent registers fit in `b` magnitude bits. -/
structure StateFits (b : ℕ) (a : ExpSum) : Prop where
  num : a.num.natAbs.size ≤ b
  den : a.den.natAbs.size ≤ b
  power : a.power.natAbs.size ≤ b
  index : a.index.natAbs.size ≤ b

/-- All intermediate and final results of `ExpSum.step` in evaluation order. -/
structure StepFits (b : ℕ) (u v : ℤ) (a : ExpSum) : Prop where
  index : (a.index + 1).natAbs.size ≤ b
  factor : (v * (a.index + 1)).natAbs.size ≤ b
  power : (a.power * u).natAbs.size ≤ b
  scaledNum : (a.num * (v * (a.index + 1))).natAbs.size ≤ b
  num : (a.num * (v * (a.index + 1)) + a.power * u).natAbs.size ≤ b
  den : (a.den * (v * (a.index + 1))).natAbs.size ≤ b

theorem StateFits.mono (s : StateFits b a) (h : b ≤ c) : StateFits c a :=
  ⟨s.num.trans h, s.den.trans h, s.power.trans h, s.index.trans h⟩

theorem StepFits.mono (s : StepFits b u v a) (h : b ≤ c) : StepFits c u v a :=
  ⟨s.index.trans h, s.factor.trans h, s.power.trans h, s.scaledNum.trans h,
    s.num.trans h, s.den.trans h⟩

theorem StepFits.next (s : StepFits b u v a) : StateFits b (a.step u v) :=
  ⟨s.num, s.den, s.power, s.index⟩

theorem start_fits : StateFits 1 ExpSum.start := by
  constructor <;> decide

/-- Multiplying by the input and next index costs their combined width,
and adding the next power costs at most one carry bit. -/
def stepGrowth (w k : ℕ) : ℕ := w + ((k + 1).log2 + 1) + 1

/-- The executable width uses the core logarithm. Since the largest next
index is positive, its bit count is exactly one more than this logarithm. -/
theorem stepGrowth_eq (w k : ℕ) : stepGrowth w k = w + (k + 1).size + 1 := by
  have hs : (k + 1).size = (k + 1).log2 + 1 :=
    le_antisymm (Nat.size_le.mpr Nat.lt_log2_self)
      (Nat.lt_size.mpr (Nat.log2_self_le (Nat.succ_ne_zero k)))
  rw [stepGrowth, hs]

theorem stepGrowth_le (w k : ℕ) : stepGrowth w k ≤ w + k + 2 := by
  have hs : (k + 1).size ≤ k + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [stepGrowth_eq]
  omega

/-- Width at iteration `i` with the index budget chosen for the whole loop. -/
def stateWidth (w k i : ℕ) : ℕ := 1 + i * stepGrowth w k

theorem stateWidth_succ (w k i : ℕ) :
    stateWidth w k (i + 1) = stateWidth w k i + stepGrowth w k := by
  unfold stateWidth
  rw [Nat.succ_mul, add_assoc]

theorem stateWidth_mono (w k : ℕ) {i j : ℕ} (h : i ≤ j) :
    stateWidth w k i ≤ stateWidth w k j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

/-- Local bound from the input widths and the physical index register.
The other register values need no sign or reachability assumptions. -/
theorem StateFits.step (s : StateFits b a) (hu : u.natAbs.size ≤ w)
    (hv : v.natAbs.size ≤ w) (hi : a.index = (i : ℤ)) (hik : i ≤ k) :
    StepFits (b + stepGrowth w k) u v a := by
  have hx : (a.index + 1).natAbs.size ≤ (k + 1).size := by
    rw [hi, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, Int.natAbs_natCast]
    exact Nat.size_le_size (Nat.succ_le_succ hik)
  have ht := mul_bits hv hx
  have hf := mul_bits s.power hu
  have hm := mul_bits s.num ht
  have hd := mul_bits s.den ht
  have hsum := add_bits hm (hf.trans (by omega))
  rw [stepGrowth_eq]
  exact ⟨hx.trans (by omega), ht.trans (by omega), hf.trans (by omega),
    hm.trans (by omega), hsum.trans (by omega), hd.trans (by omega)⟩

/-- The iteration-dependent estimate, proved directly on `partialSum`. -/
theorem partialSum_fits (hu : u.natAbs.size ≤ w) (hv : v.natAbs.size ≤ w) (hik : i ≤ k) :
    StateFits (stateWidth w k i) (partialSum u v i) := by
  induction i with
  | zero => simpa [partialSum, stateWidth] using start_fits
  | succ i ih =>
    have hi := Nat.le_of_succ_le hik
    rw [stateWidth_succ]
    exact ((ih hi).step hu hv (partialSum_index u v i) hi).next

theorem partialSum_step_fits (hu : u.natAbs.size ≤ w) (hv : v.natAbs.size ≤ w)
    (hik : i ≤ k) : StepFits (stateWidth w k (i + 1)) u v (partialSum u v i) := by
  rw [stateWidth_succ]
  exact (partialSum_fits hu hv hik).step hu hv (partialSum_index u v i) hik

/-- A common width for the inputs, all states through `k`, and all step
temporaries even if the update out of the final state is evaluated. -/
def loopWidth (w k : ℕ) : ℕ := stateWidth w k (k + 1)

/-- A quadratic majorant with no logarithms or size operations. -/
theorem loopWidth_le (w k : ℕ) : loopWidth w k ≤ (w + k + 2) ^ 2 := by
  calc
    _ ≤ 1 + (w + k + 1) * (w + k + 2) :=
      Nat.add_le_add_left (Nat.mul_le_mul (by omega : k + 1 ≤ w + k + 1) (stepGrowth_le w k)) 1
    _ ≤ (w + k + 2) ^ 2 := by nlinarith

/-- Uniform bounds with a single width parameter, for use at any loop index. -/
structure LoopFits (b : ℕ) (u v : ℤ) (k : ℕ) : Prop where
  inputU : u.natAbs.size ≤ b
  inputV : v.natAbs.size ≤ b
  counter : (k + 1).size ≤ b
  state : ∀ i ≤ k, StateFits b (partialSum u v i)
  step : ∀ i ≤ k, StepFits b u v (partialSum u v i)

theorem LoopFits.mono (s : LoopFits b u v k) (h : b ≤ c) : LoopFits c u v k :=
  ⟨s.inputU.trans h, s.inputV.trans h, s.counter.trans h,
    fun i hi => (s.state i hi).mono h, fun i hi => (s.step i hi).mono h⟩

/-- The size proof also works for arbitrary signed inputs. -/
theorem loop_fits (hu : u.natAbs.size ≤ w) (hv : v.natAbs.size ≤ w) (k : ℕ) :
    LoopFits (loopWidth w k) u v k := by
  have hg : stepGrowth w k ≤ loopWidth w k := by
    rw [loopWidth, stateWidth_succ]
    exact Nat.le_add_left _ _
  have hw : w ≤ loopWidth w k := le_trans (by rw [stepGrowth_eq]; omega) hg
  refine ⟨hu.trans hw, hv.trans hw, le_trans (by rw [stepGrowth_eq]; omega) hg, ?_, ?_⟩
  · intro i hi
    exact (partialSum_fits hu hv hi).mono (stateWidth_mono w k (Nat.le_succ_of_le hi))
  · intro i hi
    exact (partialSum_step_fits hu hv hi).mono (stateWidth_mono w k (Nat.succ_le_succ hi))

theorem loop_poly (hu : u.natAbs.size ≤ w) (hv : v.natAbs.size ≤ w) (k : ℕ) :
    LoopFits ((w + k + 2) ^ 2) u v k :=
  (loop_fits hu hv k).mono (loopWidth_le w k)

/-! ### Final dyadic rounding -/

/-- Multiplying by a power of two adds at most the exponent in bits. -/
theorem shift_bits (d : ℕ) (hx : x.natAbs.size ≤ b) :
    ((2 : ℤ) ^ d * x).natAbs.size ≤ b + d := by
  apply Nat.size_le.mpr
  rw [Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl,
    pow_add, Nat.mul_comm (2 ^ d)]
  exact Nat.mul_lt_mul_of_pos_right (Nat.size_le.mp hx) (by positivity)

/-- Registers needed to evaluate the power of two, the two division
operands, and both the integer and natural versions of the result. -/
structure RoundFits (b h : ℕ) (a : ExpSum) : Prop where
  scale : ∀ j ≤ h + 1, ((2 : ℤ) ^ j).natAbs.size ≤ b
  product : (2 ^ (h + 1) * a.den).natAbs.size ≤ b
  dividend : (2 ^ (h + 1) * a.den + a.num).natAbs.size ≤ b
  divisor : (2 * a.num).natAbs.size ≤ b
  quotient : ((2 ^ (h + 1) * a.den + a.num) / (2 * a.num)).natAbs.size ≤ b
  result : (Series.round h a).size ≤ b

theorem RoundFits.mono {h : ℕ} (s : RoundFits b h a) (hc : b ≤ c) : RoundFits c h a :=
  ⟨fun j hj => (s.scale j hj).trans hc, s.product.trans hc, s.dividend.trans hc,
    s.divisor.trans hc, s.quotient.trans hc, s.result.trans hc⟩

/-- The endpoint `2^h` may require a bit beyond the `h` fractional bits. -/
theorem round_bits (h : ℕ) (hd : 0 < a.den) (hdn : a.den ≤ a.num) :
    (Series.round h a).size ≤ h + 1 :=
  (Nat.size_le_size (round_le h hd hdn)).trans_eq Nat.size_pow

/-- Within the rounding routine, the extra width is linear in the requested
precision, independently of the number of expansion steps. -/
theorem StateFits.round (s : StateFits b a) (h : ℕ) (hd : 0 < a.den)
    (hdn : a.den ≤ a.num) : RoundFits (b + h + 2) h a := by
  have hp := shift_bits (h + 1) s.den
  have hs := add_bits hp (s.num.trans (by omega))
  have hv := mul_bits (by decide : (2 : ℤ).natAbs.size ≤ 2) s.num
  have hr := round_bits h hd hdn
  refine ⟨?_, hp.trans (by omega), hs.trans (by omega), hv.trans (by omega), ?_,
    hr.trans (by omega)⟩
  · intro j hj
    rw [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl, Nat.size_pow]
    omega
  · rw [← round_cast h hd (lt_of_lt_of_le hd hdn), Int.natAbs_natCast]
    exact hr.trans (by omega)

end CVPRelease.Expansion
