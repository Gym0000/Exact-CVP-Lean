import ExactCVP.ReleaseKernelFeeCost

/-!
# Rates in the original input indices

The numerical list lengths and the numerical old frontier never enter a
rate-zero polynomial. The rate statements for the unit also permit a
varying local rank, bounded independently of the original rank.
-/

namespace CVPRelease.KernelFee

open CVP.Parameters (Schedule Cost HasRate Fits gamma beta alpha)
open LinftySVP.Algorithm (Program)
open LinkRate (const_rate scale_rate mul_zero_rate rank_rate)
open SvcRate (pow_rate)

variable {W N B S : Cost}

theorem jump_rate (hw : HasRate W 0) :
    HasRate (fun i j => jump (W i j)) 0 :=
  ((const_rate 9).add hw).add hw

theorem budget_rate (k : ℕ) (hw : HasRate W 0) :
    HasRate (fun i j => (ScheduleRAM.budget k (W i j)).time) 0 :=
  mul_zero_rate ((const_rate 28).add (pow_rate (hw.add (const_rate 12)) 2)) (const_rate k)

theorem entry_rate (hw : HasRate W 0) :
    HasRate (fun i j => entry (W i j)) 0 :=
  (jump_rate hw).add ((budget_rate (GroupBoot.links.length+1) hw).add
    ((budget_rate 6 hw).add (jump_rate hw)))

theorem loader_rate (hw : HasRate W 0) :
    HasRate (fun i j => GroupLoad.polynomial (W i j) (W i j) (W i j)) 0 := by
  have addr := hw.add (const_rate 5)
  have side := (((((mul_zero_rate hw hw).add hw).add hw).add hw).add
    (scale_rate 2 addr)).add (const_rate 3)
  have price := ((const_rate 1).add (scale_rate 3 addr)).add (pow_rate side 2)
  have head := (const_rate 15).add ((scale_rate 16 hw).add (const_rate 61))
  have both := hw.add hw
  have tail := (((const_rate 303).add (scale_rate 13 both)).add (scale_rate 66 hw)).add
    (scale_rate 65 (mul_zero_rate (both.add (const_rate 2)) hw))
  exact mul_zero_rate price (head.add tail)

theorem credit_rate (hw : HasRate W 0) :
    HasRate (fun i j => credit (W i j)) 0 := by
  have side := ((hw.add (scale_rate 4 hw)).add hw).add (const_rate 33)
  have price := ((const_rate 49).add (scale_rate 3 hw)).add (pow_rate side 2)
  exact (mul_zero_rate price ((scale_rate 2 hw).add (const_rate 33))).add (jump_rate hw)

theorem clear_rate (hw : HasRate W 0) :
    HasRate (fun i j => clear (W i j)) 0 := by
  have price := ((const_rate 1).add (scale_rate 3 hw)).add (pow_rate (hw.add (const_rate 3)) 2)
  exact (mul_zero_rate price (const_rate RectPorts.ticks)).add (const_rate GroupClear.fee)

theorem admission_rate (hw : HasRate W 0) :
    HasRate (fun i j => admission (W i j)) 0 :=
  (((loader_rate hw).add (credit_rate hw)).add
    ((budget_rate (GroupAbort.kill.length+1) hw).add (jump_rate hw))).add (clear_rate hw)

theorem score_rate (hw : HasRate W 0) :
    HasRate (fun i j => score (W i j)) 0 := by
  have price := ((const_rate 1).add (scale_rate 3 hw)).add (pow_rate (hw.add (const_rate 1)) 2)
  have ticks := (mul_zero_rate hw ((scale_rate 10 hw).add (const_rate 17))).add (const_rate 32)
  exact mul_zero_rate price ticks

theorem visit_rate (c : Schedule) (Z : Program) (K : ℕ)
    (hn : HasRate N 0) (hw : HasRate W 0) :
    HasRate (fun i j => visit Z K (N i j) (W i j)) 0 := by
  have extra := ((const_rate 7608).add (scale_rate 269 hw)).add (scale_rate 132 hw)
  exact (admission_rate hw).add (((rectangle_rate c Z K hn hw).add extra).add (score_rate hw))

theorem reserve_rate (c : Schedule) (Z : Program) (K : ℕ)
    (hn : HasRate N 0) (hw : HasRate W 0) :
    HasRate (fun i j => reserve Z K (N i j) (W i j)) 0 := by
  have j := jump_rate hw
  have step := (j.add (visit_rate c Z K hn hw)).add j
  exact ((scale_rate 2 step).add (rectangle_rate c Z K hn hw)).add (j.add j)

theorem Unit_rate_of_rank (c : Schedule) (Z : Program) (K : ℕ)
    (hn : HasRate N 0) (hb : HasRate B 0) :
    HasRate (fun i j => Unit c Z K (N i j) (B i j)) 0 := by
  have hw := width_rate c Z hn hb
  have join := scale_rate 2 (JoinEnvelope.Unit_rate (scale_rate 7 hb))
  exact (join.add (entry_rate hw)).add (reserve_rate c Z K hn hw)

theorem Unit_rate (c : Schedule) (Z : Program) (K : ℕ) (hb : HasRate B 0) :
    HasRate (fun n L => Unit c Z K n (B n L)) 0 :=
  Unit_rate_of_rank c Z K rank_rate hb

/-- Numerical list caps are needed only for the outer multiplier. -/
def fee (c : Schedule) (Z : Program) (K : ℕ) (B S : Cost) : Cost := fun n L =>
  JoinEnvelope.factor c S n L * Unit c Z K n (B n L)

def warmFee (c : Schedule) (Z : Program) (K : ℕ) (B : Cost) : Cost :=
  fee c Z K B (JoinEnvelope.warmSize c)

/-- Counts both orientations of every trial in the hot scan. -/
def gridFee (c : Schedule) (Z : Program) (K : ℕ) (B : Cost) : Cost := fun n L =>
  JoinEnvelope.calls c n L * warmFee c Z K B n L

variable {c : Schedule} {ρ δ r : ℝ}

theorem fee_rate (fit : Fits c ρ δ) (Z : Program) (K : ℕ)
    (hb : HasRate B 0) (hs : HasRate S r) (le : r ≤ 1 - gamma c) :
    HasRate (fee c Z K B S) (1 - gamma c) :=
  mul_zero_rate (JoinEnvelope.factor_rate fit hs le) (Unit_rate c Z K hb)

theorem warmFee_rate (fit : Fits c ρ δ) (Z : Program) (K : ℕ) (hb : HasRate B 0) :
    HasRate (warmFee c Z K B) (1 - gamma c) :=
  fee_rate fit Z K hb (JoinEnvelope.warmSize_rate fit) le_rfl

theorem gridFee_rate (fit : Fits c ρ δ) (Z : Program) (K : ℕ) (hb : HasRate B 0) :
    HasRate (gridFee c Z K B) (1 - gamma c + beta c) := by
  rw [add_comm]
  exact (JoinEnvelope.calls_rate fit).mul (warmFee_rate fit Z K hb)

theorem schedule_rate (fit : Fits c ρ δ) (Z : Program) (K : ℕ) (hb : HasRate B 0) :
    HasRate (gridFee c Z K B) (1 - alpha c) :=
  (gridFee_rate fit Z K hb).raise (by linarith only [fit.margins.trials])

#print axioms fee
#print axioms warmFee
#print axioms gridFee
#print axioms loader_rate
#print axioms admission_rate
#print axioms visit_rate
#print axioms reserve_rate
#print axioms Unit_rate_of_rank
#print axioms Unit_rate
#print axioms fee_rate
#print axioms warmFee_rate
#print axioms gridFee_rate
#print axioms schedule_rate

end CVPRelease.KernelFee
