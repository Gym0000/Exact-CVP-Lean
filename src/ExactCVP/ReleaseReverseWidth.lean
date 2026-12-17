import ExactCVP.ReleaseForward
import ExactCVP.ReleaseAuxLedger
import ExactCVP.ReleasePopArraysBounds
import ExactCVP.ReleaseAuxFieldsTape
import ExactCVP.ReleaseFixedGrowthBound
import ExactCVP.ReleaseSwitchInputAux

/-! # The single auxiliary kernel at every visited record

The input fields, storage allowance and every reader estimate are fixed
before the execution. The current cursor only enters through its bit length.
-/
namespace CVPRelease.ListPrices
open LinftySVP.Algorithm (Program State)
open CVP.Parameters (Schedule Cost Fits HasRate)
open RootFee (Mode depth allowance exponent)
open RootReturn (Data)
open ListSpine (Entry RootBudget children variance desc)
open ReleaseImage (Location)
open LinkRate (const_rate scale_rate)
open RiseLoop (free base Request)

variable {m n L H g a pc b grow i unit : ℕ} {D : Data m n} {P : Program}
    {c : Schedule} {j : Mode} {ρ δ : ℝ} {W E G U R : Cost} {s u v : State}
    {hi : i+1 < (desc D H g a).frames.length} {xs : SpineLaw.Table}

def extra (c : Schedule) (j : Mode) : Cost := fun n L => FixedGrowth.growth n (column j c n) L

def incoming (P : Program) (W G : Cost) : Cost := fun n L =>
  14*startWidth W G n L + P.length.size + 12

def tableBits (P : Program) (W G : Cost) : Cost := fun n L =>
  incoming P W G n L + PopArrays.W n L (incoming P W G n L)

def callBits (P : Program) (W G : Cost) : Cost := fun n L =>
  AuxFields.fullWidth n L (tableBits P W G n L)

def switchUnit (b : ℕ) := SwitchRate.unit (SwitchInput.width b)

def chargeUnit (P : Program) (W G : Cost) : Cost := fun n L =>
  PopArrays.cacheFee n L (incoming P W G n L) +
    AuxScalar.amount (callBits P W G n L) + switchUnit (callBits P W G n L)

def reverseCost (c : Schedule) (j : Mode) (P : Program) (W G : Cost) : Cost :=
  fun n L => AuxLedger.fee n (column j c n) (callBits P W G n L) (chargeUnit P W G n L)

theorem extra_rate (fit : Fits c ρ δ) (j : Mode) : HasRate (extra c j) (exponent c j) := by
  rw [exp_eq]
  have red := reduction fit j
  exact (AuxLedger.envelope_rate red FixedGrowth.U_rate).raise (by linarith only [red.nonneg])

theorem increasing (P : Program) (W G : Cost) (n L : ℕ) :
    incoming P W G n L ≤ tableBits P W G n L ∧ tableBits P W G n L ≤ callBits P W G n L :=
  ⟨Nat.le_add_right ..,(Nat.le_add_right ..).trans (AuxFields.lt_width ..).le⟩

theorem reverse_rate (fit : Fits c ρ δ) (j : Mode) (P : Program) (hw : HasRate W 0)
    (hg : HasRate G (exponent c j)) : HasRate (reverseCost c j P W G) (exponent c j) := by
  have h₀ := startWidth_rate hw (FinishRate.size_rate hg)
  have h₁ : HasRate (incoming P W G) 0 :=
    ((scale_rate 14 h₀).add (const_rate P.length.size)).add (const_rate 12)
  have h₂ : HasRate (tableBits P W G) 0 := h₁.add (PopArrays.W_rate h₁)
  have h₃ : HasRate (callBits P W G) 0 := AuxFields.fullWidth_rate h₂
  have h₄ : HasRate (chargeUnit P W G) 0 :=
    ((PopArrays.cacheFee_rate h₁).add (AuxScalar.rate h₃)).add
      (SwitchRate.unit_rate (SwitchInput.width_rate h₃))
  have red := reduction fit j
  rw [exp_eq]
  exact (AuxLedger.fee_rate red h₃ h₄).raise (by linarith only [red.nonneg])

theorem switch_aux {job : AuxEntry.Job m n} {ok : AuxEntry.Valid job}
    (h : AuxScalar.Bounds ok pc b) (host : P.length.size ≤ b) :
    ForestSwitch.price (AuxSeal.args ok) job.basis job.point job.cur.variance (AuxSeal.child ok)
      false (AuxSeal.ports ok) P.length (pc+1353) ≤ SpineBudget.volume (AuxSeal.args ok)*switchUnit b := by
  have f := SwitchInput.auxiliary h host
  have inputs : SwitchRate.Inputs (AuxSeal.args ok) job.basis job.point job.cur.variance
      (AuxSeal.child ok) (AuxSeal.ports ok) P.length (pc+1353) (SwitchInput.width b) :=
    ⟨f.toSizes,f.ambient,f.inner,f.projection,f.depth,f.ports,f.children,f.signed,f.wire,f.rational⟩
  have bill := SwitchRate.price_le inputs (fun _ => ⟨ok.projected.2,ok.ctx.positive⟩) false
  exact bill.trans_eq (congrArg (· * switchUnit b) (Nat.mul_comm _ _))

#print axioms extra_rate
#print axioms increasing
#print axioms reverse_rate
#print axioms switch_aux
end CVPRelease.ListPrices
