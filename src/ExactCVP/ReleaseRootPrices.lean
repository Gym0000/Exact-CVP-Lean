import ExactCVP.ReleaseListPrices

/-! # Reduce both list prices to bounded physical root generation -/
namespace CVPRelease.ListPrices
open LinftySVP.Algorithm (Program State)
open CVP.Parameters (Schedule Cost Fits HasRate alpha gamma)
open RootFee (Mode depth allowance exponent)
open RootReturn (Data)
open ReleaseImage (Location Grants Bounded PaidLists)
open RoundArena (Small)

variable {m n L H g a pc : ℕ} {D : Data m n} {P : Program}
    {c : Schedule} {j : Mode} {ρ δ : ℝ} {W E R : Cost}

def grant (j : Mode) (c : Schedule) (E : Cost) : Cost := fun n L => E n L + RootFee.room j c n L
def clock (j : Mode) (c : Schedule) (W E R : Cost) : Cost :=
  fun n L => R n L + RootFee.price j c (scalar W E) n L

theorem small (fit : Fits c ρ δ) (j : Mode) (he : Small E) : Small (grant j c E) :=
  he.add (FinishRate.size_rate (RootFee.rates fit RootFee.dataWidth_rate j).allocation)

theorem time (fit : Fits c ρ δ) (he : Small E) (hw : HasRate W 0)
    (hr : HasRate R (exponent c j)) : HasRate (clock j c W E R) (exponent c j) :=
  hr.add (RootFee.rates fit (scalar_rate hw he) j).time

/-- All addresses are where the entry would be installed. The numerical
budget is chosen before observing the actual machine state or any child. -/
def Prefix (P : Program) (D : Data m n) (H g a pc room time : ℕ) : Prop :=
  ∃ unit grow work,
    (∀ s : State, s.pc = pc → ∀ h : ListSpine.Entry D H g a s,
      ListSpine.Budget D H g a unit grow P s ∧ ListSpine.RootBudget h P grow work room) ∧
    ListSpine.price D H g a unit grow pc + work ≤ time

def Prefixes (c : Schedule) (j : Mode) (P : Program) (W E R : Cost) : Prop :=
  ∀ {m n : ℕ} (D : Data m n) (L H g a pc : ℕ), Instance j c D L →
    Location D H g a pc (W n L) → Prefix P D H g a pc (E n L) (R n L)

def RootRates : Prop :=
  ∀ {c : Schedule} {ρ δ : ℝ}, Fits c ρ δ → ∀ j : Mode,
    ∃ E : Cost, Small E ∧ ∀ (P : Program) (W : Cost), HasRate W 0 →
      ∃ R : Cost, HasRate R (exponent c j) ∧ Prefixes c j P W E R

theorem direct (prefixes : Prefixes c .cold P W E R) (h : Instance .cold c D L)
    (loc : Location D H g a pc (W n L)) :
    ColdConsumer.Invoice D H g a pc P (H+grant .cold c E n L) (digit n L)
      (clock .cold c W E R n L) := by
  obtain ⟨unit,grow,work,run,total⟩ := prefixes D L H g a pc h loc
  let tail := RootFee.price .cold c (scalar W E) n L
  exact ⟨⟨unit,grow,work,E n L,tail⟩,run,cold h loc E,Nat.add_le_add_right total _⟩

theorem shifted (prefixes : Prefixes c .hot P W E R) (h : Instance .hot c D L)
    (loc : Location D H g a pc (W n L)) :
    WarmConsumer.Priced P D H g a pc (grant .hot c E n L) (clock .hot c W E R n L) := by
  obtain ⟨unit,grow,work,run,total⟩ := prefixes D L H g a pc h loc
  let tail := RootFee.price .hot c (scalar W E) n L
  exact ⟨⟨unit,grow,work,E n L,tail⟩,run,hot h loc E,Nat.add_le_add_right total _⟩

theorem list_rates (all : RootRates) : ReleaseImage.ListRates := by
  intro c ρ δ fit
  obtain ⟨D,hd,directories⟩ := all fit .cold
  obtain ⟨H,hh,warm⟩ := all fit .hot
  let a : Grants := ⟨grant .cold c D,grant .hot c H,digit⟩
  have valid : Bounded a := ⟨small fit _ hd,small fit _ hh,digit_rate⟩
  refine ⟨a,valid,?_⟩
  intro P W hw
  obtain ⟨dc,dh,dcost⟩ := directories P W hw
  obtain ⟨hc,ht,hcost⟩ := warm P W hw
  refine ⟨clock .cold c W D dc,clock .hot c W H hc,time fit hd hw dh,time fit hh hw ht,?_,?_⟩
  · intro m n r L F g G pc ok depth cap loc
    exact direct dcost ⟨ok,depth,cap⟩ loc
  · intro m n r L F g G pc ok depth cap loc
    exact shifted hcost ⟨ok,depth,cap⟩ loc

theorem quantitative (all : RootRates) :
    Public.QuantitativeReduction ReleaseImage.compile :=
  ReleaseImage.from_rates (list_rates all)

#print axioms small
#print axioms time
#print axioms direct
#print axioms shifted
#print axioms list_rates
#print axioms quantitative
end CVPRelease.ListPrices
