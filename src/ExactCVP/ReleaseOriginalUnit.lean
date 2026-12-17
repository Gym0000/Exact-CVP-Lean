import ExactCVP.ReleaseListSplit
import ExactCVP.ReleaseOrigMeter
import ExactCVP.ReleaseSwitchRatePrice

/-! # The actual original-rank controller has no outstanding tree price assumption -/
namespace CVPRelease.ListPrices
open LinftySVP.Algorithm (Program State)
open CVP.Parameters (Schedule Cost Fits HasRate)
open RootFee (Mode depth allowance exponent)
open RootReturn (Data)
open ListSpine (Entry RootBudget children variance)
open OriginalCast (basis widen child)
open OrigMeter (SwitchInputs TreeAt forestArgs outputs)
open TreeTailRate (inputCap fullUnit volume)
open SwitchRate (headUnit)
open LinkRate (const_rate scale_rate)
open CVP

variable {m n L H g a pc b f grow : ℕ} {D : Data m n} {P : Program}
    {c : Schedule} {j : Mode} {ρ δ : ℝ} {W E G U R : Cost}
    {C : children D} {hd : 15*D.d ≤ n}

def originalUnit (b : ℕ) :=
  2*VacantRate.Unit b + (VacantRate.jumpUnit b +
    2*fullUnit (inputCap b) (headUnit (inputCap b)) (headUnit (inputCap b)))

theorem original_rate (h : HasRate W 0) :
    HasRate (fun n L => originalUnit (W n L)) 0 :=
  let cap := TreeTailRate.inputCap_rate h
  let heads := SwitchRate.headUnit_rate cap
  (scale_rate 2 (VacantRate.Unit_rate h)).add
    ((VacantRate.jumpUnit_rate h).add (scale_rate 2 (TreeTailRate.fullUnit_rate cap heads heads)))

theorem local_price {x : ForestArgs.Args} {A : Spec.Basis m (15*x.d+x.tail)}
    {t : Fin m → ℚ} {Q : ℚ} {ys : ForestSwitch.Children x A Q} {ptr : FreshForest.Ports}
    (sz : VacantRate.Sizes x L pc b)
    (count : ys.length.size ≤ b) (ports : TreeTailRate.PortBits ptr b)
    (full : LinearIndependent ℚ A.col) (pos : 0 < Q)
    (fresh : ∀ h : 0 < ys.length,
      TreeTailRate.Inputs x (FreshForest.reader x A t Q ys h) (ForestSwitch.start pc) b)
    (fields : ∀ h : 0 < ys.length, HeadRate.ReaderSize (FreshForest.reader x A t Q ys h) b) :
    ForestSwitch.price x A t Q ys true ptr L pc ≤ volume x.reps x.arrivals x.cap * originalUnit b := by
  by_cases ne : 0 < ys.length
  · have v := fresh ne
    have rise := TreeTailRate.le_inputCap b
    have prep := SwitchRate.uniform_head v.batch (SwitchRate.widen_reader (fields ne) rise)
      (SwitchRate.widen_ports ports rise) (v.site.trans rise) full pos true
    have raw := TreeTailRate.cost_le_separate v prep
    have charge := (SwitchRate.test_le (x:=x) (A:=A) (Q:=Q) (xs:=ys) sz.start count).trans
      (Nat.le_mul_of_pos_left _ (TreeTailRate.volume_pos x))
    rw [ForestSwitch.price,dite_eq_left ne]
    unfold originalUnit
    rw [Nat.mul_add,Nat.mul_add]
    exact le_trans (Nat.add_le_add charge raw) (Nat.le_add_left ..)
  · have zero : ys = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (not_lt.mp ne))
    rw [zero]
    exact (SwitchRate.vacant_price sz true ptr A t Q).trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))

theorem switch (h : SwitchInputs hd C f L pc b) :
    TreeAt hd C f L pc (originalUnit b) := by
  let x := forestArgs D C f
  let A := basis (widen hd) D.A
  let Q := variance D
  let ys := child (widen hd) D.A Q C
  let loc := pc+5459+760
  let ptr := outputs D C f
  have counts : SpineBudget.listVolume n D.d D.a = volume x.reps x.arrivals x.cap :=
    Nat.mul_comm ..
  change ForestSwitch.price x A D.t Q ys true ptr L loc ≤ _
  rw [counts]
  have code : loc.size ≤ b := h.labels (5459+760) (by decide)
  have sz : VacantRate.Sizes x L loc b := ⟨h.vacant.toBounds,h.vacant.host,code⟩
  exact local_price (x:=x) (A:=A) (t:=D.t) (Q:=Q) (ys:=ys) (ptr:=ptr)
    sz h.count h.ports h.full h.positive h.fresh h.fields

theorem rule (hd : 15*D.d ≤ n) (H g a grow L pc b : ℕ) :
    OrigMeter.TreeRule hd H g a grow L pc b (originalUnit b) :=
  fun _ _ _ _ _ h => switch h

#print axioms originalUnit
#print axioms original_rate
#print axioms switch
#print axioms rule
end CVPRelease.ListPrices
