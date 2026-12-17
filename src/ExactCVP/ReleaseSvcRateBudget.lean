import ExactCVP.ReleaseSvcRatePhysical

/-!
# Regenerating a hot net on every warm trial

This accounting allows independent tapes on every draw and gives no credit
for sharing a table. The per-draw host allowance and the number of outer
repetitions are separate inputs to the estimate.
-/

namespace CVPRelease.SvcRate

open CVP.Parameters
open LinkRate (const_rate scale_rate mul_zero_rate)
open LinftySVP.Algorithm (Program)

variable {c : CVP.Parameters.Schedule} {ρ δ : ℝ}
    {F p pc l T factor H k price host : Cost}

/-- Both floors round down, including when the rank is below the cutoff. -/
theorem multiplicity_rate (fit : Fits c ρ δ) :
    HasRate (fun n _ => 2 ^ (132 * hot c n + labels c n)) (132 * gamma c + beta c) := by
  refine ⟨0, fun η hη => ⟨1, one_pos, fun n _ => ?_⟩⟩
  rw [pow_zero, mul_one, Nat.cast_one, one_mul, Nat.cast_pow, Nat.cast_ofNat, ← expTwo_nat]
  apply expTwo_le
  push_cast
  linarith only [(fit.floor_hot n).1, (fit.floor_labels n).1,
    mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) n)]

theorem regeneration_margin (fit : Fits c ρ δ) :
    132 * gamma c + beta c + ρ < 1 - gamma c := by
  linarith only [fit.preprocessing, fit.gamma_bounds.1, fit.margins.order.2]

/-- The polynomial factor may absorb any fixed number of rate-zero factors,
including those with independent sublinear errors. -/
theorem regeneration_rate (fit : Fits c ρ δ) (hf : HasRate factor 0) (hq : HasRate price ρ) :
    HasRate (fun n L => factor n L * 2 ^ (132 * hot c n + labels c n) * price n L)
      (132 * gamma c + beta c + ρ) := by
  simpa only [zero_add] using (hf.mul (multiplicity_rate fit)).mul hq

/-- Direct statement for the true returning price, with the stronger saving. -/
theorem regenerated_price_rate (fit : Fits c ρ δ) (hr : 0 ≤ ρ) (hf : HasRate factor 0)
    (hF : SmallBits F) (hp : SmallBits p) (hb : SmallBits pc) (hl : HasRate l 0)
    (ht : HasRate T ρ) (S : Program) :
    HasRate (fun n L => factor n L * 2 ^ (132 * hot c n + labels c n) *
      Decode.price (F n L) (p n L) (pc n L) S.length (l n L) (T n L)) (1 - gamma c) :=
  (regeneration_rate fit hf (price_rate_of_bits hr hF hp hb hl ht S.length)).raise
    (regeneration_margin fit).le

/-- Number of potential service intervals, allowing every attempted draw
to issue a query and generating a whole new net on each trial. -/
def draws (c : CVP.Parameters.Schedule) (factor H k : Cost) : Cost :=
  fun n L => factor n L * 2 ^ labels c n * Moves.repetitions (H n L) (hot c n) (k n L)

/-- The two spare confidence bits and the padded bins are included. -/
theorem draws_rate (fit : Fits c ρ δ) (hf : HasRate factor 0)
    (hh : HasRate H 0) (hk : HasRate k 0) :
    HasRate (draws c factor H k) (132 * gamma c + beta c) := by
  have poly := mul_zero_rate
    (mul_zero_rate (scale_rate 75497472 (hh.add (const_rate 17)))
      (pow_rate (hh.add constant_one) 2)) ((hh.add hk).add (const_rate 2))
  have bound := (mul_zero_rate hf poly).mul (multiplicity_rate fit)
  rw [zero_add] at bound
  refine bound.mono fun n L => ?_
  unfold draws
  refine (Nat.mul_le_mul_left _ (WeakStable.count _ _ _)).trans_eq ?_
  rw [pow_add]
  ac_rfl

/-- A separate allowance on every attempted draw includes the surrounding
host work even when no query was issued. -/
def hotCost (c : CVP.Parameters.Schedule) (factor H k price host : Cost) : Cost :=
  fun n L => draws c factor H k n L * (price n L + host n L)

theorem hotCost_rate (fit : Fits c ρ δ) (hr : 0 ≤ ρ) (hf : HasRate factor 0)
    (hh : HasRate H 0) (hk : HasRate k 0) (hq : HasRate price ρ) (hu : HasRate host 0) :
    HasRate (hotCost c factor H k price host) (1 - gamma c) :=
  ((draws_rate fit hf hh hk).mul (hq.add (hu.raise hr))).raise (regeneration_margin fit).le

/-- Specialize the count to all the physical calls covered by a common
rectangular query cap. Its argument is the basis length plus the height. -/
theorem hot_query_rate {B : Cost} (fit : Fits c ρ δ) (hr : 0 ≤ ρ)
    (hf : HasRate factor 0) (hh : HasRate H 0) (hk : HasRate k 0) (hu : HasRate host 0)
    (hF : SmallBits F) (hp : SmallBits p) (hb : SmallBits pc)
    (hB : HasRate B 0) (ht : HasRate T ρ) (S : Program) :
    HasRate (hotCost c factor H k (queryPrice S T F p pc (fun n L => B n L + H n L)) host)
      (1 - gamma c) :=
  hotCost_rate fit hr hf hh hk (queryPrice_rate hr hF hp hb (hB.add hh) ht S) hu

/-- The service budget can be added to a separately charged search schedule.
This is a numerical bound. Applying it to an entire machine requires the
corresponding bounds for its remaining host work. -/
theorem schedule_with_service_rate {g r u service : Cost} (fit : Fits c ρ δ)
    (hg : HasRate g 0) (hr : HasRate r 0) (hu : HasRate u 0)
    (hs : HasRate service (1 - gamma c)) :
    HasRate (withSpace (fun n L => totalCost c g r u n L + service n L)) (1 - alpha c) := by
  have le : 1 - gamma c ≤ 1 - alpha c :=
    sub_le_sub_left (fit.margins.order.1.trans fit.margins.order.2).le _
  exact ((fit.cost_rate hg hr hu).add (hs.raise le)).space (sub_nonneg.mpr fit.alpha_lt_one.le)

#print axioms regenerated_price_rate
#print axioms draws_rate
#print axioms hotCost_rate
#print axioms hot_query_rate
#print axioms schedule_with_service_rate

end CVPRelease.SvcRate
