import ExactCVP.ReleaseListController

/-! # Split the remaining numerical estimate before choosing address widths -/
namespace CVPRelease.ListPrices
open LinftySVP.Algorithm (Program State)
open CVP.Parameters (Schedule Cost Fits HasRate alpha gamma)
open RootFee (Mode depth allowance exponent)
open RootReturn (Data)
open ListSpine (Entry RootBudget)
open ReleaseImage (Location)
open LinkRate (const_rate mul_zero_rate)

variable {m n L H g a pc : ℕ} {D : Data m n} {P : Program}
    {c : Schedule} {j : Mode} {ρ δ : ℝ} {W E G U R : Cost}

def column (j : Mode) (c : Schedule) := fun n => depth c n j
def quota (j : Mode) (c : Schedule) := fun n => allowance c n j
noncomputable def saving (j : Mode) (c : Schedule) : ℝ :=
  match j with | .cold => alpha c | .hot => gamma c

theorem reduction (fit : Fits c ρ δ) (j : Mode) :
    SpineBudget.Reduction (column j c) (quota j c) (saving j c) := by
  cases j
  · exact SpineBudget.direct_reduction fit
  · exact SpineBudget.hot_reduction fit

theorem exp_eq (j : Mode) (c : Schedule) : exponent c j = 1-saving j c := by cases j <;> rfl

def Backward (c : Schedule) (j : Mode) (P : Program) (W G U : Cost) : Prop :=
  ∀ {m n : ℕ} (D : Data m n) (L H g a pc : ℕ), Instance j c D L →
    Location D H g a pc (W n L) →
    ∀ s : State, s.pc = pc → Entry D H g a s → ListSpine.Budget D H g a (U n L) (G n L) P s

def Forward (c : Schedule) (j : Mode) (P : Program) (W G E R : Cost) : Prop :=
  ∀ {m n : ℕ} (D : Data m n) (L H g a pc : ℕ), Instance j c D L →
    Location D H g a pc (W n L) →
    ∀ s : State, s.pc = pc → ∀ h : Entry D H g a s, RootBudget h P (G n L) (R n L) (E n L)

def backTime (W G U : Cost) : Cost := fun n L =>
  let b := startWidth W G n L
  ListMeter.Unit b + (U n L+1)*RisePrice.poly (controller b)

theorem backTime_rate (fit : Fits c ρ δ) (hw : HasRate W 0)
    (hg : HasRate G (exponent c j)) (hu : HasRate U (exponent c j)) :
    HasRate (backTime W G U) (exponent c j) := by
  have base := startWidth_rate hw (FinishRate.size_rate hg)
  have pos := (RootFee.range fit j).1
  have scalar := RisePrice.poly_rate (controller_rate base)
  have visits := hu.add ((const_rate 1).raise pos)
  exact ((ListMeter.Unit_rate base).raise pos).add (mul_zero_rate visits scalar)

theorem prefixes (earlier : Backward c j P W G U) (later : Forward c j P W G E R) :
    Prefixes c j P W E (fun n L => backTime W G U n L + R n L) := by
  intro m n D L H g a pc h loc
  exact ⟨U n L,G n L,R n L,(fun s eq e =>
    ⟨earlier D L H g a pc h loc s eq e,later D L H g a pc h loc s eq e⟩),
    Nat.add_le_add_right (h.price (h.meter loc G) (U n L)) _⟩

def ReverseRates : Prop :=
  ∀ {c : Schedule} {ρ δ : ℝ}, Fits c ρ δ → ∀ j : Mode,
    ∃ G : Cost, HasRate G (exponent c j) ∧ ∀ (P : Program) (W : Cost), HasRate W 0 →
      ∃ U : Cost, HasRate U (exponent c j) ∧ Backward c j P W G U

def ForwardRates : Prop :=
  ∀ {c : Schedule} {ρ δ : ℝ}, Fits c ρ δ → ∀ (j : Mode) (G : Cost),
    HasRate G (exponent c j) →
    ∃ E : Cost, HasRate E (exponent c j) ∧ ∀ (P : Program) (W : Cost), HasRate W 0 →
      ∃ R : Cost, HasRate R (exponent c j) ∧ Forward c j P W G E R

theorem root_rates (earlier : ReverseRates) (later : ForwardRates) : RootRates := by
  intro c ρ δ fit j
  obtain ⟨G,hg,pre⟩ := earlier fit j
  obtain ⟨E,he,post⟩ := later fit j G hg
  refine ⟨E,FinishRate.size_rate he,?_⟩
  intro P W hw
  obtain ⟨U,hu,one⟩ := pre P W hw
  obtain ⟨R,hr,two⟩ := post P W hw
  exact ⟨_,(backTime_rate fit hw hg hu).add hr,prefixes one two⟩

theorem from_forests (earlier : ReverseRates) (later : ForwardRates) :
    Public.QuantitativeReduction ReleaseImage.compile :=
  quantitative (root_rates earlier later)

#print axioms reduction
#print axioms backTime_rate
#print axioms prefixes
#print axioms root_rates
#print axioms from_forests
end CVPRelease.ListPrices
