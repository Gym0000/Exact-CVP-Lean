import ExactCVP.ReleaseMovePriceOne

/-! # The complete draw count and the binary width of growing bases -/

namespace CVPRelease.MovePrice

open Spec (Basis)
open MatVec (Mat)
open CVP.Parameters (Cost HasRate Schedule Fits hot gamma expTwo expTwo_le expTwo_nat)
open InputBounds (W W_rate)
open LinkRate (const_rate addressBits_rate mul_zero_rate)

variable {m n h u L P i k a d z : ℕ} {B : Basis m n} {M : Mat m n} {e : ℤ}
  {F : Cost} {c : Schedule} {ρ δ : ℝ}

/-- The shared batch at confidence four, without a warm-trial multiplier. -/
def countBudget (c : Schedule) : Cost := fun n L => W L * 2^(132 * hot c n)

theorem Bounds.count_le (b : Bounds B M e h u L) (c : Schedule) :
    Moves.repetitions h (hot c n) 4 ≤ countBudget c n L :=
  b.repetitions _

theorem hotPower_rate (fit : Fits c ρ δ) :
    HasRate (fun n _ => 2^(132 * hot c n)) (132 * gamma c) := by
  refine ⟨0, fun η hη => ⟨1, one_pos, fun n _ => ?_⟩⟩
  rw [pow_zero, mul_one, Nat.cast_one, one_mul, Nat.cast_pow, Nat.cast_ofNat, ← expTwo_nat]
  apply expTwo_le
  push_cast
  linarith only [(fit.floor_hot n).1, mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) n)]

theorem countBudget_rate (fit : Fits c ρ δ) : HasRate (countBudget c) (132 * gamma c) := by
  have rate := W_rate.mul (hotPower_rate fit)
  rw [zero_add] at rate
  exact rate

/-- Additional cells only. The caller's actual initial frontier is kept separate. -/
def extra (c : Schedule) : Cost := fun n L => countBudget c n L * incrementBudget n L

theorem extra_rate (fit : Fits c ρ δ) : HasRate (extra c) (132 * gamma c) :=
  mul_zero_rate (countBudget_rate fit) incrementBudget_rate

theorem Bounds.extra_le (b : Bounds B M e h u L) (c : Schedule) :
    Moves.repetitions h (hot c n) 4 * MoveOne.increment h B ≤ extra c n L :=
  Nat.mul_le_mul (b.count_le c) b.increment_le

/-- F bounds the width of the starting frontier. Its numerical value is
never charged per draw, even when it grows faster than a fixed exponential. -/
def grownBits (c : Schedule) (F : Cost) : Cost := fun n L => F n L + (extra c n L).size + 1

theorem grownBits_rate (fit : Fits c ρ δ) (hf : HasRate F 0) : HasRate (grownBits c F) 0 :=
  (hf.add (addressBits_rate (extra_rate fit))).add (const_rate 1)

theorem le_grownBits (c : Schedule) (F : Cost) (n L : ℕ) : F n L ≤ grownBits c F n L :=
  (Nat.le_add_right ..).trans (Nat.le_add_right ..)

theorem Bounds.frontier_size (b : Bounds B M e h u L) (hp : P.size ≤ F n L) (c : Schedule) :
    (P + Moves.repetitions h (hot c n) 4 * MoveOne.increment h B).size ≤ grownBits c F n L :=
  (ClipRAM.sum_width ..).trans
    (Nat.add_le_add_right (Nat.add_le_add hp (Nat.size_le_size (b.extra_le c))) _)

/-- Fixed rescaling and translation of any address in the covered interval. -/
def scaledBits (F : Cost) (a d : ℕ) : Cost := fun n L => a.size + F n L + d.size + 1

theorem scaledBits_rate (hf : HasRate F 0) (a d : ℕ) : HasRate (scaledBits F a d) 0 :=
  (((const_rate a.size).add hf).add (const_rate d.size)).add (const_rate 1)

theorem scaled_size (hp : P.size ≤ F n L) (hz : z ≤ a*P + d) :
    z.size ≤ scaledBits F a d n L := by
  have prod := (IssuedClip.product_size a P).trans (Nat.add_le_add_left hp a.size)
  exact (Nat.size_le_size hz).trans ((ClipRAM.sum_width ..).trans
    (Nat.add_le_add_right (Nat.add_le_add_right prod _) _))

theorem Bounds.scaled_frontier_size (b : Bounds B M e h u L) (hp : P.size ≤ F n L)
    (hz : z ≤ a*(P + Moves.repetitions h (hot c n) 4 * MoveOne.increment h B) + d) :
    z.size ≤ scaledBits (grownBits c F) a d n L :=
  scaled_size (b.frontier_size hp c) hz

/-- A finite prefix suffices. Later bases can have any values whatsoever. -/
theorem growth_prefix (bases : ℕ → ℕ)
    (step : ∀ j < k, bases (j+1) ≤ MoveOne.limit (bases j) h B) (hi : i ≤ k) :
    bases i ≤ bases 0 + i * MoveOne.increment h B := by
  induction i with
  | zero => simp
  | succ i ih =>
    have lt : i < k := hi
    rw [Nat.succ_mul, ← Nat.add_assoc]
    refine (step i lt).trans ?_
    rw [MoveOne.limit_eq]
    exact Nat.add_le_add_right (ih lt.le) _

/-- Includes the terminal address after the last draw. -/
theorem Bounds.growth (b : Bounds B M e h u L) (bases : ℕ → ℕ)
    (hp : (bases 0).size ≤ F n L)
    (step : ∀ j < k, bases (j+1) ≤ MoveOne.limit (bases j) h B)
    (hk : k ≤ Moves.repetitions h (hot c n) 4) (hi : i ≤ k) :
    bases i ≤ bases 0 + i * MoveOne.increment h B ∧ (bases i).size ≤ grownBits c F n L := by
  have val := growth_prefix bases step hi
  exact ⟨val, (Nat.size_le_size (val.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hi.trans hk)) _))).trans
      (b.frontier_size hp c)⟩

/-- Even the reservation for the current draw fits in the same interval. -/
theorem Bounds.reservation (b : Bounds B M e h u L) (bases : ℕ → ℕ)
    (hp : (bases 0).size ≤ F n L)
    (step : ∀ j < k, bases (j+1) ≤ MoveOne.limit (bases j) h B)
    (hk : k ≤ Moves.repetitions h (hot c n) 4) (hi : i < k) :
    (MoveOne.limit (bases i) h B).size ≤ grownBits c F n L := by
  have val : MoveOne.limit (bases i) h B ≤ bases 0 + (i+1) * MoveOne.increment h B := by
    rw [MoveOne.limit_eq, Nat.succ_mul, ← Nat.add_assoc]
    exact Nat.add_le_add_right (growth_prefix bases step hi.le) _
  exact (Nat.size_le_size (val.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_trans hi hk)) _))).trans
      (b.frontier_size hp c)

#print axioms Bounds.count_le
#print axioms hotPower_rate
#print axioms countBudget_rate
#print axioms extra_rate
#print axioms Bounds.extra_le
#print axioms grownBits_rate
#print axioms le_grownBits
#print axioms Bounds.frontier_size
#print axioms scaledBits_rate
#print axioms scaled_size
#print axioms Bounds.scaled_frontier_size
#print axioms growth_prefix
#print axioms Bounds.growth
#print axioms Bounds.reservation

end CVPRelease.MovePrice
