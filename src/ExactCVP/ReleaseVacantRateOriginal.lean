import ExactCVP.ReleaseVacantRateAllocation

/-! # Uniform rates indexed by original rank, in either repetition mode -/

namespace CVPRelease.VacantRate
open ForestArgs (Args listArgs)
open CVP.Parameters (Cost HasRate Fits hot gamma extra extra_rate)
open LinkRate (const_rate scale_rate mul_zero_rate)

variable {X : ℕ → ℕ → Args} {B len pc : Cost} {r : ℝ}

theorem padding_rate (k : ℕ) (hk : k ≤ 5) :
    HasRate (fun n _ => 2^(k*Regime.pad n)) 0 := by
  apply extra_rate.mono
  intro n L
  rw [Regime.pad_eq]
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_right _ hk).trans (Nat.le_add_left ..))

/-- The auxiliary repetition formula contains a power of two in the
padding of the original rank. Neither the mode nor the current rank is fixed. -/
theorem repetitions_rate (hb : HasRate B 0) (rank : ∀ n L, (X n L).n = n)
    (sizes : ∀ n L, Bounds (X n L) (B n L)) :
    HasRate (fun n L => (X n L).reps) 0 := by
  have pad : HasRate (fun n _ => 2^Regime.pad n) 0 := by
    simpa only [one_mul] using padding_rate 1 (by decide)
  have full := scale_rate 32 (hb.add (hb.add (const_rate 2)))
  have count := ((hb.add hb).add (hb.add (scale_rate 2 hb))).add (const_rate 1)
  have aux := mul_zero_rate (scale_rate 16 pad) count
  apply (full.add aux).mono
  intro n L
  have h := sizes n L
  have w := (X n L).w_le.trans h.rank
  have ell := (X n L).ell_le.trans (Nat.mul_le_mul_left 2 h.rank)
  unfold Args.reps
  split
  · apply le_trans _ (Nat.le_add_left ..)
    rw [Args.auxiliary, Cover.repetitions_eq]
    have eq : (X n L).w = Regime.pad n := congrArg Regime.pad (rank n L)
    rw [eq]
    exact Nat.mul_le_mul le_rfl (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add h.current (eq ▸ w)) (Nat.add_le_add h.confidence ell)) _)
  · apply le_trans _ (Nat.le_add_right ..)
    exact Nat.mul_le_mul_left 32 (Nat.add_le_add h.rank (Nat.add_le_add_right h.confidence 2))

/-- The two unpadded exponents together determine the outside rate.
There is no hypothesis on the number of rows that survive. -/
def exponent (x : Args) := max (x.l-x.d) (x.a+19*x.d)

theorem factor_rate (hb : HasRate B 0) (rank : ∀ n L, (X n L).n = n)
    (sizes : ∀ n L, Bounds (X n L) (B n L))
    (base : HasRate (fun n L => 2^exponent (X n L)) r) :
    HasRate (fun n L => factor (X n L)) r := by
  have one : HasRate (fun _ _ => 1) r := base.mono fun _ _ => Nat.one_le_two_pow
  have padded := mul_zero_rate base (padding_rate 4 (by decide))
  have entries : HasRate (fun n L => (X n L).arrivals + (X n L).cap + 1) r := by
    apply ((padded.add padded).add one).mono
    intro n L
    rw [Args.arrivals_eq, Args.cap_eq, Args.arrivalExp, Args.capExp, Args.w,
      rank, ← pow_add]
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (le_max_left ..) _))
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (le_max_right ..) _))) _
  have visits := (repetitions_rate hb rank sizes).mul entries
  rw [zero_add] at visits
  exact visits.add one

/-- Time, allocation and actual available list slots share the same rate.
Only the original rank is tied to the first argument of the cost functions. -/
theorem original_rate (hb : HasRate B 0) (rank : ∀ n L, (X n L).n = n)
    (sizes : ∀ n L, Sizes (X n L) (len n L) (pc n L) (B n L))
    (base : HasRate (fun n L => 2^exponent (X n L)) r) :
    HasRate (fun n L => VacantForest.cost (X n L) (len n L) (pc n L)) r ∧
    HasRate (fun n L => allocation (X n L)) r ∧
    HasRate (fun n L => (X n L).slots) r := by
  have headers := fun n L => (sizes n L).toBounds
  have f := factor_rate hb rank headers base
  refine ⟨cost_rate hb f sizes, allocation_rate hb f headers, f.mono ?_⟩
  intro n L
  unfold Args.slots factor
  exact (Nat.mul_le_mul_left _ (show (X n L).cap ≤
    (X n L).arrivals + (X n L).cap + 1 by omega)).trans (Nat.le_add_right ..)

/-- A concrete original-rank specialization at the hot split. The balance
condition only serves to bound both exponents by the stated scheduling rate. -/
theorem hot_list_rate {c : CVP.Parameters.Schedule} {ρ δ : ℝ} {a i f : Cost}
    (fit : Fits c ρ δ) (hb : HasRate B 0)
    (sizes : ∀ n L, Sizes (listArgs n (hot c n) (a n L) (i n L) (f n L))
      (len n L) (pc n L) (B n L))
    (balance : ∀ n L, a n L + 20*hot c n ≤ n) :
    HasRate (fun n L => VacantForest.cost
      (listArgs n (hot c n) (a n L) (i n L) (f n L)) (len n L) (pc n L)) (1-gamma c) := by
  let Y := fun n L => listArgs n (hot c n) (a n L) (i n L) (f n L)
  refine (original_rate (X:=Y) hb (fun _ _ => rfl) sizes ((JoinEnvelope.limit_rate fit).mono ?_)).1
  intro n L
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 512))
  apply Nat.pow_le_pow_right (by decide)
  change max (n-hot c n) (a n L+19*hot c n) ≤ n-hot c n
  have := balance n L
  omega

#print axioms exponent
#print axioms repetitions_rate
#print axioms factor_rate
#print axioms original_rate
#print axioms hot_list_rate
end CVPRelease.VacantRate
