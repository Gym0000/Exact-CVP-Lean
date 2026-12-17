import ExactCVP.ReleaseFuelRateGrid

/-! # One-call and complete-scan envelopes in the original two parameters -/
namespace CVPRelease.FuelRate

open CVP.Parameters (Schedule Cost HasRate cold hot labels table alpha beta gamma Fits
  expTwo expTwo_nat expTwo_le expTwo_add)
open LinkRate (const_rate mul_zero_rate scale_rate)
open FinishRate (listFactor factor payloadBits capLimit)
open InputBounds (W)

variable {sch : Schedule} {ρ δ r : ℝ} {PC Init Gap : Cost} {c : Call} {n L P f g : ℕ}

/-- Rank exponents before weakening to the released schedule. -/
noncomputable def directExponent (sch : Schedule) := 1 - beta sch + 151 * alpha sch
noncomputable def hotExponent (sch : Schedule) := 59/100 + 151 * gamma sch

def mass (n L a d : ℕ) := listFactor a d * factor n L

def oneBits (n L a d P f : ℕ) :=
  payloadBits n L (P+8) + f + Moves.bits (mass n L a d) + capLimit n L

def onePrice (n L a d P f : ℕ) := mass n L a d * unit (oneBits n L a d P f)

def directPrice (sch : Schedule) (n L P f : ℕ) :=
  onePrice n L (n-labels sch n) (cold sch n) P f

def hotPrice (sch : Schedule) (n L P f : ℕ) :=
  onePrice n L (table n) (hot sch n) P f

/-- This includes the four draws in Compete.boost for every block. -/
def repetitions (sch : Schedule) (n : ℕ) := GridSolve.blockSize sch n * 4

def scheduleMass (sch : Schedule) (n L : ℕ) :=
  W L * (listFactor (n-labels sch n) (cold sch n) +
    2 * repetitions sch n * listFactor (table n) (hot sch n)) * factor n L

/-- The placement width P covers both the basis port and the entry PC.
The other two external parameters are the initial cursor and gap widths. -/
def scheduleBits (sch : Schedule) (n L P f g : ℕ) :=
  FinishRate.batchBits (payloadBits n L (P+8)) f g (Moves.bits (scheduleMass sch n L)) +
    capLimit n L

def schedulePrice (sch : Schedule) (n L P f g : ℕ) :=
  scheduleMass sch n L * unit (scheduleBits sch n L P f g)

theorem shifted {pc : ℕ} (hp : pc.size ≤ P) : (pc+107).size ≤ P+8 := by
  have := FinishRate.size_add pc 107
  have : (107:ℕ).size = 7 := rfl
  omega

theorem Issued.mass_le (h : Issued c L) : c.weight ≤ mass c.n L c.a c.d := h.data.weight

theorem Issued.one (h : Issued c L) (pc : c.pc.size ≤ P) (p : c.p.size ≤ P)
    (free : c.plan.free.size ≤ f) :
    let w := oneBits c.n L c.a c.d P f
    Small c w ∧ c.cap ≤ w ∧ c.price ≤ onePrice c.n L c.a c.d P f := by
  intro w
  have data := h.data.payload (shifted pc)
  have bound : c.R+1 ≤ mass c.n L c.a c.d ∧ c.K+1 ≤ mass c.n L c.a c.d ∧
      c.cap+1 ≤ mass c.n L c.a c.d :=
    ⟨c.tail.counters.1.trans h.mass_le,c.tail.counters.2.1.trans h.mass_le,
      c.tail.counters.2.2.trans h.mass_le⟩
  have r := Nat.size_le_size (Nat.le_of_succ_le bound.1)
  have k := Nat.size_le_size (Nat.le_of_succ_le bound.2.1)
  have cp := Nat.size_le_size (Nat.le_of_succ_le bound.2.2)
  have raw : payloadBits c.n L (P+8) ≤ w ∧ f ≤ w ∧ (mass c.n L c.a c.d).size ≤ w ∧
      capLimit c.n L ≤ w := by
    unfold w oneBits
    rw [Moves.bits_eq]
    omega
  have sz : W L ≤ w ∧ P ≤ w := by
    have le := raw.1
    unfold payloadBits at le
    omega
  have pay : FinishRate.Payload c.tail w := by
    have v : payloadBits c.tail.n L (P+8) ≤ w := raw.1
    exact ⟨data.rows.trans v,data.cols.trans v,data.wire.trans v,data.roots.trans v,
      data.moves.trans v,data.a.trans v,data.d.trans v,data.b.trans v,data.q.trans v,data.pc.trans v⟩
  have sm : Small c w :=
    ⟨⟨pay.rows,pay.cols,pay.wire,(FinishRate.inputWidth_eq _ _).trans_le (max_le pay.roots pay.moves),
      r.trans raw.2.2.1,k.trans raw.2.2.1,free.trans raw.2.1,cp.trans raw.2.2.1,
      pay.a,pay.d,pay.b,pay.q,pay.pc⟩,p.trans sz.2,h.x.trans sz.1,h.y.trans sz.1⟩
  exact ⟨sm, (show c.cap ≤ capLimit c.n L from h.data.cap).trans raw.2.2.2,
    sm.price.trans (Nat.mul_le_mul_right _ h.mass_le)⟩

private theorem pow_rate {e : ℕ → ℕ} (bound : ∀ n : ℕ, (e n : ℝ) ≤ r*n+1) :
    HasRate (fun n _ => Nat.pow 2 (e n)) r := by
  refine ⟨0,fun η pos => ⟨2,by decide,fun n _ => ?_⟩⟩
  dsimp only
  rw [pow_zero,mul_one,Nat.pow_eq,Nat.cast_pow,Nat.cast_ofNat,← expTwo_nat]
  have atOne : expTwo 1 = 2 := by simp [CVP.Parameters.expTwo]
  refine (expTwo_le ((bound n).trans (show r*n+1 ≤ (r+η)*n+1 by
    gcongr; exact le_add_of_nonneg_right pos.le))).trans_eq ?_
  rw [expTwo_add,atOne,mul_comm]

theorem direct_factor_rate (fit : Fits sch ρ δ) :
    HasRate (fun n _ => listFactor (n-labels sch n) (cold sch n)) (directExponent sch) := by
  apply pow_rate
  intro n
  rw [Nat.cast_add,Nat.cast_sub (InputBounds.labels_le sch n),Nat.cast_mul,Nat.cast_ofNat]
  unfold directExponent
  linarith only [(fit.floor_labels n).2, (fit.floor_cold n).1]

theorem hot_factor_rate (fit : Fits sch ρ δ) :
    HasRate (fun n _ => listFactor (table n) (hot sch n)) (hotExponent sch) := by
  apply pow_rate
  intro n
  push_cast
  unfold hotExponent
  linarith only [(CVP.Parameters.table_round n).2,(fit.floor_hot n).1]

theorem repetitions_rate (fit : Fits sch ρ δ) :
    HasRate (fun n _ => 2 * repetitions sch n) (beta sch) := by
  apply scale_rate
  apply mul_zero_rate _ (const_rate 4)
  apply scale_rate
  apply pow_rate
  intro n
  exact (fit.floor_labels n).1.trans (le_add_of_nonneg_right zero_le_one)

theorem savings (fit : Fits sch ρ δ) :
    beta sch + hotExponent sch ≤ directExponent sch ∧
    directExponent sch ≤ 1-alpha sch ∧ hotExponent sch ≤ 1-gamma sch ∧
    0 ≤ directExponent sch := by
  unfold directExponent hotExponent alpha beta
  constructor
  · linarith only [fit.gamma_bounds.2]
  exact ⟨by linarith only [fit.gamma_bounds.1],by linarith only [fit.gamma_bounds.2],
    by linarith only [fit.gamma_bounds.2]⟩

theorem one_rate {a d : ℕ → ℕ} (exp : HasRate (fun n _ => listFactor (a n) (d n)) r)
    (pc : HasRate PC 0) (init : HasRate Init 0) :
    HasRate (fun n L => oneBits n L (a n) (d n) (PC n L) (Init n L)) 0 ∧
    HasRate (fun n L => onePrice n L (a n) (d n) (PC n L) (Init n L)) r := by
  have w := mul_zero_rate exp FinishRate.factor_rate
  have small := (((FinishRate.payloadBits_rate (pc.add (const_rate 8))).add init).add
    (FinishRate.size_rate w)).add FinishRate.capLimit_rate
  simp only [onePrice,oneBits,Moves.bits_eq]
  exact ⟨small,mul_zero_rate w (unit_rate small)⟩

theorem single_rates (fit : Fits sch ρ δ) (pc : HasRate PC 0) (init : HasRate Init 0) :
    HasRate (fun n L => directPrice sch n L (PC n L) (Init n L)) (directExponent sch) ∧
    HasRate (fun n L => hotPrice sch n L (PC n L) (Init n L)) (hotExponent sch) ∧
    HasRate (fun n L => directPrice sch n L (PC n L) (Init n L)) (1-alpha sch) ∧
    HasRate (fun n L => hotPrice sch n L (PC n L) (Init n L)) (1-gamma sch) := by
  have direct := (one_rate (a := fun n => n-labels sch n) (d := cold sch)
    (direct_factor_rate fit) pc init).2
  have warm := (one_rate (a := table) (d := hot sch) (hot_factor_rate fit) pc init).2
  exact ⟨direct,warm,direct.raise (savings fit).2.1,warm.raise (savings fit).2.2.1⟩

/-- This sharper rate charges only the postprocessors. It still includes
the 128 times 2^labels repetitions, both sides, and all ordered pairs. -/
theorem mass_rate (fit : Fits sch ρ δ) :
    HasRate (scheduleMass sch) (directExponent sch) := by
  have both := (direct_factor_rate fit).add
    (((repetitions_rate fit).mul (hot_factor_rate fit)).raise (savings fit).1)
  have w := InputBounds.W_rate.mul both
  rw [zero_add] at w
  exact mul_zero_rate w FinishRate.factor_rate

theorem schedule_rates (fit : Fits sch ρ δ) (pc : HasRate PC 0) (init : HasRate Init 0)
    (gap : HasRate Gap 0) :
    HasRate (fun n L => scheduleBits sch n L (PC n L) (Init n L) (Gap n L)) 0 ∧
    HasRate (fun n L => schedulePrice sch n L (PC n L) (Init n L) (Gap n L))
      (directExponent sch) ∧
    HasRate (fun n L => schedulePrice sch n L (PC n L) (Init n L) (Gap n L))
      (1-alpha sch) := by
  have small : HasRate (fun n L => scheduleBits sch n L (PC n L) (Init n L) (Gap n L)) 0 := by
    simp only [scheduleBits,Moves.bits_eq]
    exact (FinishRate.batchBits_rate (FinishRate.payloadBits_rate (pc.add (const_rate 8)))
      init gap (FinishRate.size_rate (mass_rate fit))).add FinishRate.capLimit_rate
  have pay := mul_zero_rate (mass_rate fit) (unit_rate small)
  exact ⟨small,pay,pay.raise (savings fit).2.1⟩

#print axioms mass
#print axioms onePrice
#print axioms directPrice
#print axioms hotPrice
#print axioms repetitions
#print axioms scheduleMass
#print axioms scheduleBits
#print axioms schedulePrice
#print axioms Issued.one
#print axioms single_rates
#print axioms mass_rate
#print axioms schedule_rates

end CVPRelease.FuelRate
