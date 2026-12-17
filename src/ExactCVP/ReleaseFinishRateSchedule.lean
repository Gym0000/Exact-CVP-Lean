import ExactCVP.ReleaseFinishRateGrid

/-!
# Absorption by the CVP schedule

Each requested depth d incurs 19*d for the raw forest and 132*d for
the shared prefix. Padding, confidence four, the cap and the original
field-width bound form a common rate-zero multiplier.
-/
namespace CVPRelease.FinishRate

open CVP.Parameters (Schedule Cost cold hot labels table padding HasRate work listWork
  directWork componentWork trialWork alpha)
open InputBounds (W W_rate)
open LinkRate (const_rate scale_rate mul_zero_rate succ_rate rank_rate length_rate)

variable {sch : Schedule} {ρ δ : ℝ} {n L a d : ℕ} {c : Call}

/-- Factor outside the exponential part of a single list charge. -/
def factor (n L : ℕ) :=
  (ForestInput.count n 4 + 1)*(W L + 1)*(capLimit n L + 1)*Nat.pow 2 (4*Regime.pad n)

def listFactor (a d : ℕ) := Nat.pow 2 (a+151*d)

/-- All direct and repeated warm calls, including both tagged targets.
The multiplier W covers both filtered positions and ordered pairs. -/
def massLimit (sch : Schedule) (n L : ℕ) :=
  W L * (listFactor (n-labels sch n) (cold sch n) +
    2 * GridSolve.blockSize sch n * listFactor (table n) (hot sch n)) * factor n L

theorem succ_pow {i p e : ℕ} (h : i ≤ p * 2^e) : i+1 ≤ (p+1)*2^e := by
  rw [Nat.add_mul, one_mul]
  exact Nat.add_le_add h (Nat.two_pow_pos _)

private theorem combine_factors (r k c a b p : ℕ) :
    r*(a*p)*(k*b)*c = a*b*(r*k*c*p) := by ac_rfl

private theorem move_work (w t f : ℕ) : w*(32*t)*f = t*(32*w*f) := by ac_rfl

/-- The only numerical powers of two here arise from the two input
cardinalities. Dictionary capacity contributes no such factor. -/
theorem GridBounds.weight (h : GridBounds c L) :
    c.weight ≤ listFactor c.a c.d * factor c.n L := by
  refine (Nat.mul_le_mul (Nat.mul_le_mul (succ_pow h.R) (succ_pow h.K))
    (Nat.succ_le_succ h.cap)).trans_eq ?_
  simp only [listFactor, factor, Regime.pad_eq, Nat.pow_eq]
  rw [show c.a+151*c.d = c.a+19*c.d+132*c.d by omega, pow_add _ _ (132*c.d),
    pow_add _ _ (4*padding c.n)]
  exact combine_factors _ _ _ _ _ _

theorem listFactor_le (n a d : ℕ) : listFactor a d ≤ listWork n d a :=
  (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show a+151*d ≤ a+155*d by omega)).trans (Nat.le_add_left ..)

theorem massLimit_le (sch : Schedule) (n L : ℕ) :
    massLimit sch n L ≤ work sch n * (32 * W L * factor n L) := by
  have coldPart : listFactor (n-labels sch n) (cold sch n) ≤ 32 * directWork sch n :=
    (listFactor_le n _ _).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hotPart : 2 * GridSolve.blockSize sch n * listFactor (table n) (hot sch n) ≤
      32 * (2^labels sch n * trialWork sch n) := by
    have low : 2 * listFactor (table n) (hot sch n) ≤ trialWork sch n :=
      (Nat.mul_le_mul_left 2 (listFactor_le n _ _)).trans (Nat.le_add_right ..)
    rw [GridSolve.blockSize,Nat.pow_eq,
      show 2 * (32 * 2^labels sch n) * listFactor (table n) (hot sch n) =
        32 * (2^labels sch n * (2 * listFactor (table n) (hot sch n))) by ac_rfl]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ low)
  have both := Nat.add_le_add coldPart hotPart
  rw [← Nat.mul_add] at both
  have part := both.trans (Nat.mul_le_mul_left 32
    (show directWork sch n + 2^labels sch n * trialWork sch n ≤ work sch n from
      Nat.add_le_add_right (Nat.le_add_left ..) _))
  exact (Nat.mul_le_mul_right (factor n L) (Nat.mul_le_mul_left (W L) part)).trans_eq
    (move_work _ _ _)

theorem capLimit_rate : HasRate capLimit 0 := by
  have one := const_rate 1
  have cells := one.add (mul_zero_rate length_rate
    (one.add (one.add (mul_zero_rate rank_rate W_rate))))
  exact ((((const_rate 3).add rank_rate).add W_rate).add (scale_rate 2 cells)).add one

theorem payloadBits_rate {P : Cost} (h : HasRate P 0) :
    HasRate (fun n L => payloadBits n L (P n L)) 0 := by
  have x := (length_rate.add rank_rate).add W_rate
  have u := scale_rate 72 (SvcRate.pow_rate (succ_rate le_rfl x) 11)
  exact (x.add u).add h

theorem padding_rate : HasRate (fun n _ => 2^padding n) 0 := by
  refine HasRate.of_sublinear CVP.Parameters.padding_small 1 0 ?_
  intro n L
  rw [pow_zero,mul_one,Nat.cast_one,one_mul,zero_mul,zero_add,
    Nat.cast_pow,Nat.cast_ofNat,CVP.Parameters.expTwo_nat]

theorem factor_rate : HasRate factor 0 := by
  have blocks := scale_rate 32 (rank_rate.add (const_rate (4+2)))
  have f := mul_zero_rate (mul_zero_rate (succ_rate le_rfl blocks) (succ_rate le_rfl W_rate))
    (succ_rate le_rfl capLimit_rate)
  have pad := SvcRate.pow_rate padding_rate 4
  unfold factor
  simp only [Regime.pad_eq,Nat.pow_eq,Nat.mul_comm 4 (padding _),pow_mul]
  exact mul_zero_rate f pad

theorem massLimit_rate (fit : CVP.Parameters.Fits sch ρ δ) :
    HasRate (massLimit sch) (1-alpha sch) :=
  (mul_zero_rate fit.work_rate (mul_zero_rate (scale_rate 32 W_rate) factor_rate)).mono
    (massLimit_le sch)

#print axioms factor
#print axioms listFactor
#print axioms massLimit
#print axioms GridBounds.weight
#print axioms massLimit_le
#print axioms payloadBits_rate
#print axioms factor_rate
#print axioms massLimit_rate

end CVPRelease.FinishRate
