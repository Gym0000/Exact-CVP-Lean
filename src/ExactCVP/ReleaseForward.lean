import ExactCVP.ReleaseOriginalUnit

/-! # Original-rank time and allocation, uniform in all accepted requests -/
namespace CVPRelease.ListPrices
open LinftySVP.Algorithm (Program State)
open CVP.Parameters (Schedule Cost Fits HasRate)
open RootFee (Mode depth allowance exponent)
open RootReturn (Data)
open ListSpine (Entry RootBudget children variance)
open ReleaseImage (Location)
open LinkRate (const_rate)
open OrigMeter (gridWidth)

variable {m n L H g a pc b f grow : ℕ} {D : Data m n} {P : Program}
    {c : Schedule} {j : Mode} {ρ δ : ℝ} {W G : Cost}

def site (P : Program) (W G : Cost) : Cost := fun n L =>
  W n L + (G n L).size + P.length.size

def item (c : Schedule) (j : Mode) (P : Program) (W G : Cost) : Cost :=
  fun n L => originalUnit (OrigMeter.switchWidth n (quota j c n) (gridWidth n L) (site P W G n L))

def reserve (c : Schedule) (j : Mode) (G : Cost) : Cost :=
  fun n L => OrigMeter.allowance n (column j c n) (quota j c n) (gridWidth n L) (G n L)

def topCost (c : Schedule) (j : Mode) (P : Program) (W G : Cost) : Cost :=
  fun n L => OrigMeter.work n (column j c n) (quota j c n) (gridWidth n L)
    (site P W G n L) (item c j P W G n L)

theorem site_rate (P : Program) (hw : HasRate W 0) (hg : HasRate G (exponent c j)) :
    HasRate (site P W G) 0 :=
  (hw.add (FinishRate.size_rate hg)).add (const_rate P.length.size)

theorem top_rate (fit : Fits c ρ δ) (hg : HasRate G (exponent c j))
    (P : Program) (hw : HasRate W 0) :
    HasRate (topCost c j P W G) (exponent c j) := by
  have red := reduction fit j
  have v := site_rate P hw hg
  have unit : HasRate (item c j P W G) 0 :=
    original_rate (OrigMeter.switchWidth_rate (OrigMeter.exponent_rate red) OrigMeter.gridWidth_rate v)
  rw [exp_eq]
  exact OrigMeter.work_rate red OrigMeter.gridWidth_rate v unit

theorem reserve_rate (fit : Fits c ρ δ) (hg : HasRate G (exponent c j)) :
    HasRate (reserve c j G) (exponent c j) := by
  rw [exp_eq] at hg ⊢
  exact OrigMeter.allowance_rate (reduction fit j) OrigMeter.gridWidth_rate hg

theorem forward (c : Schedule) (j : Mode) (P : Program) (W G : Cost) :
    Forward c j P W G (reserve c j G) (topCost c j P W G) := by
  intro m n D L H g a pc h loc s pos e
  have allowed : OrigMeter.Allowed D := h.spine.allowed
  obtain ⟨data,children⟩ := OrigMeter.table_fields allowed h.rows h.spine.input h.xSize h.ySize
  have here : OrigMeter.Site H (G n L) s.pc P.length (site P W G n L) := by
    have := loc.cursor
    have := loc.site
    rw [pos,site]
    constructor <;> omega
  have hd : column j c n = D.d := h.split_eq.symm
  have ha : quota j c n = D.a := h.table_eq.symm
  rw [topCost,reserve,item,hd,ha]
  exact OrigMeter.rootBudget_of_rule e allowed data children here (rule e.split H g a (G n L) P.length s.pc _)

theorem forward_rates : ForwardRates := by
  intro c ρ δ fit j G hg
  exact ⟨_,reserve_rate fit hg,fun P W hw => ⟨_,top_rate fit hg P hw,forward c j P W G⟩⟩

theorem from_reversal (backward : ReverseRates) :
    Public.QuantitativeReduction ReleaseImage.compile :=
  from_forests backward forward_rates

#print axioms forward
#print axioms top_rate
#print axioms reserve_rate
#print axioms forward_rates
#print axioms from_reversal
end CVPRelease.ListPrices
