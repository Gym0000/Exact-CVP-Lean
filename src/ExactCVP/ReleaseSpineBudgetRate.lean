import ExactCVP.ReleaseSpineBudgetRequest

/-!
# Original-rank cost functions

The full first-cut saving is retained for projected work. In the original
forest the two exponents are bounded separately, before multiplication
by repetitions. The remaining factors have uniform rate zero.
-/

namespace CVPRelease.SpineBudget

open CVP.Parameters (Schedule Cost HasRate Fits cold hot labels table alpha gamma
  expTwo expTwo_le expTwo_add expTwo_sub expTwo_nat constant_one)
open LinkRate (rank_rate const_rate scale_rate mul_zero_rate)
open SpineLaw (confidence)

variable {D E : ℕ → ℕ} {s ρ δ : ℝ} {c : Schedule} {U : Cost}

theorem logarithm_le (n : ℕ) : Regime.logarithm n ≤ 2*n := by
  rw [Regime.logarithm, ScalarBounds.bits_eq_size]
  exact (Setup.size_self _).trans (Nat.sub_le ..)

theorem confidence_rate : HasRate (fun n _ => confidence n) 0 :=
  (const_rate 6).add ((scale_rate 2 rank_rate).mono fun n _ => logarithm_le n)

theorem pad_rate : HasRate (fun n _ => Regime.pad n) 0 :=
  rank_rate.mono fun n _ => RecursiveWidth.pad_le n

theorem pow_pad_rate (k : ℕ) : HasRate (fun n _ => 2^(k * Regime.pad n)) 0 := by
  refine HasRate.of_sublinear (CVP.Parameters.padding_small.const_mul_left (k : ℝ)) 1 0 ?_
  intro n L
  rw [Regime.pad_eq, zero_mul, zero_add, pow_zero, mul_one, Nat.cast_one, one_mul,
    ← Nat.cast_mul, expTwo_nat, Nat.cast_pow, Nat.cast_ofNat]

theorem residual_rate (D : ℕ → ℕ) : HasRate (fun n _ => residual n (D n)) 0 :=
  rank_rate.mono fun _ _ => Nat.sub_le ..

theorem treeLimit_rate (D : ℕ → ℕ) : HasRate (fun n _ => treeLimit n (D n)) 0 := by
  have w : HasRate (fun n _ => 2 ^ Regime.pad n) 0 := by
    simpa only [one_mul] using pow_pad_rate 1
  exact mul_zero_rate (scale_rate 16 w)
    ((((residual_rate D).add pad_rate).add confidence_rate).add constant_one)

theorem repetitions_rate (D : ℕ → ℕ) :
    HasRate (fun n _ => residual n (D n) * treeLimit n (D n)) 0 :=
  mul_zero_rate (residual_rate D) (treeLimit_rate D)

/-- Only the floor error is absorbed by the constant. The two indices
of HasRate are independent even below the rank cutoff. -/
theorem saved_pow_rate (k : ℕ) (le : ∀ n, D n ≤ n)
    (lower : ∀ n, s * n ≤ (D n : ℝ) + k) :
    HasRate (fun n _ => 2 ^ (n - D n)) (1-s) := by
  refine ⟨0,fun η hη => ⟨2^k,Nat.two_pow_pos _,fun n _ => ?_⟩⟩
  rw [pow_zero, mul_one, Nat.cast_pow, Nat.cast_ofNat, ← expTwo_sub (le n),
    Nat.cast_pow, Nat.cast_ofNat, ← expTwo_nat, ← expTwo_add]
  apply expTwo_le
  linarith only [lower n, mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) n)]

/-- The only numerical properties of a schedule used to pay a request. -/
structure Reduction (D E : ℕ → ℕ) (s : ℝ) : Prop where
  nonneg : 0 ≤ s
  upper : s ≤ 1
  split : ∀ n, 16 * D n ≤ n
  floor : ∀ n, s * n < (D n : ℝ) + 1
  cap : ∀ n, E n + 19 * D n ≤ n - D n

theorem direct_reduction (fit : Fits c ρ δ) :
    Reduction (cold c) (fun n => n - labels c n) (alpha c) := by
  refine ⟨fit.margins.saving.le,fit.alpha_lt_one.le,?_,fun n => (fit.floor_cold n).2,?_⟩
  · intro n
    have := (fit.integer n).direct
    have := InputBounds.labels_le c n
    omega
  · intro n
    have := (fit.integer n).direct
    have := InputBounds.labels_le c n
    omega

theorem hot_reduction (fit : Fits c ρ δ) : Reduction (hot c) table (gamma c) := by
  refine ⟨fit.gamma_bounds.1.le,by linarith only [fit.gamma_bounds.2],?_,
    fun n => (fit.floor_hot n).2,?_⟩
  · intro n
    have := (fit.integer n).width
    omega
  · intro n
    have := (fit.integer n).list
    omega

namespace Reduction

variable (red : Reduction D E s)
include red

theorem first_rate : HasRate (fun n _ => 2 ^ residual n (D n)) (1-16*s) := by
  refine saved_pow_rate (D := fun n => 16*D n) 16 red.split ?_
  intro n
  push_cast
  linarith only [red.floor n]

theorem cap_rate : HasRate (fun n _ => ForestCost.treeCap n (residual n (D n))) (1-16*s) := by
  refine (mul_zero_rate red.first_rate (pow_pad_rate 4)).mono fun n _ => ?_
  rw [← pow_add]
  exact le_rfl

theorem rowLimit_rate : HasRate (fun n _ => rowLimit n (D n)) (1-16*s) := by
  simpa only [add_zero] using red.cap_rate.mul (treeLimit_rate D) |>.mono
    (f := fun n _ => rowLimit n (D n)) (fun _ _ => (Nat.mul_comm ..).le)

theorem recordLimit_rate : HasRate (fun n _ => recordLimit n (D n)) (1-16*s) :=
  (scale_rate 2 red.rowLimit_rate).mono (fun _ _ => recordLimit_le ..)

theorem listPower_rate : HasRate (fun n _ => 2^(n-D n+4*Regime.pad n)) (1-s) := by
  have pow := saved_pow_rate (D := D) (s := s) 1 (fun n => by have := red.split n; omega)
    (fun n => by rw [Nat.cast_one]; exact (red.floor n).le)
  refine (mul_zero_rate pow (pow_pad_rate 4)).mono fun n _ => ?_
  rw [pow_add]

theorem listVolume_rate : HasRate (fun n _ => listVolume n (D n) (E n)) (1-s) := by
  have leaves : HasRate (fun n _ => 2^(E n+19*D n+4*Regime.pad n)) (1-s) :=
    red.listPower_rate.mono fun n _ =>
      Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (red.cap n) _)
  exact mul_zero_rate ((red.listPower_rate.add leaves).add
    (constant_one.raise (sub_nonneg.mpr red.upper))) (scale_rate 32 (rank_rate.add (const_rate 6)))

theorem budget_rate : HasRate (fun n _ => budget n (D n) (E n)) (1-s) := by
  have aux := red.recordLimit_rate.raise (show 1-16*s ≤ 1-s by linarith only [red.nonneg])
  exact ((mul_zero_rate aux (const_rate 3)).add red.listVolume_rate).add
    (aux.add (constant_one.raise (sub_nonneg.mpr red.upper)))

end Reduction

/-- One complete request with an arbitrary uniform rate-zero charge per item. -/
def envelope (D E : ℕ → ℕ) (unit : Cost) : Cost :=
  fun n L => budget n (D n) (E n) * unit n L

def direct (c : Schedule) := envelope (cold c) (fun n => n - labels c n)
def heated (c : Schedule) := envelope (hot c) table

theorem envelope_rate (red : Reduction D E s) (hu : HasRate U 0) :
    HasRate (envelope D E U) (1-s) := mul_zero_rate red.budget_rate hu

theorem direct_rate (fit : Fits c ρ δ) (hu : HasRate U 0) :
    HasRate (direct c U) (1-alpha c) := envelope_rate (direct_reduction fit) hu

theorem hot_rate (fit : Fits c ρ δ) (hu : HasRate U 0) :
    HasRate (heated c U) (1-gamma c) := envelope_rate (hot_reduction fit) hu

/-- Useful when the caller measures a different supported run at each
size, or takes any smaller numerical envelope. -/
theorem charge_rate {charge : Cost} (red : Reduction D E s) (hu : HasRate U 0)
    (le : ∀ n L, charge n L ≤ budget n (D n) (E n) * U n L) :
    HasRate charge (1-s) := (envelope_rate red hu).mono le

theorem polynomial_rate {B : Cost} (hb : HasRate B 0) (k r : ℕ) :
    HasRate (fun n L => k * (B n L + 1)^r) 0 :=
  scale_rate k (SvcRate.pow_rate (hb.add constant_one) r)

end CVPRelease.SpineBudget
