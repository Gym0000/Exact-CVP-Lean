import ExactCVP.ReleaseAuxRateFrame

/-! # Counts at the truncated auxiliary rank

A bound on the number of copies alone costs zero exponential rate.
The factor for raw slots has the rate of the residual rank power. The
padding in both computations is determined by the original rank.
-/

namespace CVPRelease.AuxRate

open CVP.Parameters (Schedule Fits HasRate Cost alpha beta gamma hot cold extra extra_rate
  expTwo expTwo_le expTwo_add expTwo_sub expTwo_nat)
open LinkRate (rank_rate scale_rate const_rate mul_zero_rate succ_rate)
open ForestArgs (emitArgs)

def copies (n l : ℕ) := Cover.repetitions l (Regime.pad n) (6+Regime.logarithm n)
def cap (n l : ℕ) := ForestCost.treeCap n l
def slots (n l : ℕ) := copies n l * cap n l

theorem emit (n l i f : ℕ) :
    let x := emitArgs n l i f
    let u := ForestLoop.Batch.fromArgs x
    x.d = 0 ∧ u.n = l ∧ u.base = f ∧ u.count = copies n l ∧ u.cap = cap n l ∧
    u.slots = slots n l ∧
    u.slots = 16 * 2^(l+5*Regime.pad n) * (l+Regime.pad n+(6+Regime.logarithm n)+1) := by
  intro x u
  refine ⟨rfl, Nat.zero_add _, rfl, rfl, ForestArgs.emit_caps.2, ?_, ?_⟩
  · rw [ForestLoop.Batch.slots, show u.cap = cap n l from ForestArgs.emit_caps.2]
    rfl
  · rw [ForestLoop.Batch.slots, show u.cap = cap n l from ForestArgs.emit_caps.2,
      Regime.pad_eq]
    exact ForestCost.rows_eq n (6+Regime.logarithm n) l

theorem slots_eq (n l : ℕ) : slots n l = ForestCost.rows n (6+Regime.logarithm n) l := rfl

theorem copies_mono (n : ℕ) : Monotone (copies n) := by
  intro l r le
  unfold copies Cover.repetitions
  gcongr

theorem slots_mono (n : ℕ) : Monotone (slots n) := fun _ _ h => ForestCost.rows_mono _ _ h

theorem cap_mono (n : ℕ) : Monotone (cap n) := by
  intro l r le
  unfold cap ForestCost.treeCap
  simp only [Nat.pow_eq]
  gcongr

theorem pad_rate (k : ℕ) (hk : k ≤ 5) :
    HasRate (fun n _ => 2^(k*Regime.pad n)) 0 := by
  apply extra_rate.mono
  intro n L
  rw [Regime.pad_eq, extra]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_right _ hk).trans (Nat.le_add_left ..))

theorem copies_rate : HasRate (fun n _ => copies n n) 0 := by
  have p : HasRate (fun n _ => 2^Regime.pad n) 0 := by
    simpa only [one_mul] using pad_rate 1 (by decide)
  have w : HasRate (fun n _ => Regime.pad n) 0 :=
    rank_rate.mono fun n _ => (emitArgs n 0 0 0).w_le
  have l : HasRate (fun n _ => Regime.logarithm n) 0 :=
    (scale_rate 2 rank_rate).mono fun n _ => (emitArgs n 0 0 0).ell_le
  exact mul_zero_rate (scale_rate 16 p)
    (succ_rate le_rfl ((rank_rate.add w).add ((const_rate 6).add l)))

/-- Rank is bounded by both the original dimension and the caller's
residual bound. The rank function may depend on the input length. -/
def quota (R : Cost) : Cost := fun n L => slots n (min n (R n L))

def RankRate (R : Cost) (r : ℝ) : Prop :=
  HasRate (fun n L => 2^(R n L)) r

theorem quota_rate {R : Cost} {r : ℝ} (h : RankRate R r) : HasRate (quota R) r := by
  apply (mul_zero_rate (mul_zero_rate h (pad_rate 4 (by decide))) copies_rate).mono
  intro n L
  rw [quota, slots, Nat.mul_comm, ← pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right (min_le_right ..) _)) (copies_mono n (min_le_left ..))

def residual (d : ℕ → ℕ) : Cost := fun n _ => n - 16*d n

/-- This hypothesis comes directly from the boolean position filter. -/
theorem truncated {m n l d : ℕ} {A : Spec.Basis m n} {q : ℚ}
    (mem : q ∈ GridSolve.positions A d) (down : l ≤ n - (Projector.step A q n).cut.val) :
    l ≤ n-16*d := by
  have := GridSolve.saved A mem
  omega

theorem residual_rate {d : ℕ → ℕ} {s : ℝ}
    (small : ∀ n, 16*d n ≤ n) (rounding : ∀ n, s*n < (d n:ℝ)+1) :
    RankRate (residual d) (1-16*s) := by
  refine ⟨0, fun η pos => ⟨2^16, by decide, fun n _ => ?_⟩⟩
  change ((2^(n-16*d n):ℕ):ℝ) ≤ _
  rw [pow_zero, mul_one, Nat.cast_pow, Nat.cast_ofNat,
    ← expTwo_sub (small n), Nat.cast_pow, Nat.cast_ofNat, ← expTwo_nat, ← expTwo_add]
  push_cast
  apply expTwo_le
  linarith only [rounding n, mul_nonneg pos.le (Nat.cast_nonneg (α := ℝ) n)]

variable {c : Schedule} {ρ δ : ℝ}

theorem hot_rank (h : Fits c ρ δ) : RankRate (residual (hot c)) (1-16*gamma c) :=
  residual_rate (fun n => by have := (h.integer n).width; omega) (fun n => (h.floor_hot n).2)

theorem cold_rank (h : Fits c ρ δ) : RankRate (residual (cold c)) (1-16*alpha c) :=
  residual_rate (fun n => by
    have := (h.integer n).trials
    have := (h.integer n).width
    omega) (fun n => (h.floor_cold n).2)

theorem hot_nonneg (h : Fits c ρ δ) : 0 ≤ 1-16*gamma c := by
  linarith only [h.gamma_bounds.2]

theorem cold_nonneg (h : Fits c ρ δ) : 0 ≤ 1-16*alpha c := by
  unfold alpha beta
  linarith only [h.gamma_bounds.2]

#print axioms emit
#print axioms copies_rate
#print axioms quota_rate
#print axioms truncated
#print axioms hot_rank
#print axioms cold_rank

end CVPRelease.AuxRate
