import ExactCVP.ReleaseImageData

/-! # A common, numerical single-list obligation

The two grants for high words and the digit limit do not depend on
addresses. Only after fixing these three functions do we choose the
time bounds, which can use a uniform upper bound on address widths.
-/
namespace CVPRelease.ReleaseImage
open LinftySVP.Algorithm (Program State)
open CVP.Parameters (Schedule Cost Fits HasRate alpha gamma cold hot table labels)
open Spec (Basis Coeff cvpBits)
open RootReturn (Data)
open TrialStock (atReg)

structure Location {m n : ℕ} (D : Data m n) (F g a pc b : ℕ) : Prop where
  fields : D.fields ≤ F
  matrix : D.matrix ≤ F
  target : D.target ≤ F
  moves : D.moves ≤ F
  columns : g ≤ F
  cache : a ≤ F
  cursor : F.size ≤ b
  site : pc.size ≤ b

variable {c : Schedule} {S Z P : Program} {U H D W : Cost} {ρ δ : ℝ} {a : Grants}

/-- Explicit statements at all points, with no filtering of the return law. -/
structure PaidLists (c : Schedule) (P : Program) (a : Grants) (W D H : Cost) : Prop where
  direct : ∀ {m n : ℕ} (r : Data m n) (L F g G pc : ℕ), ListData.Bounds c r L →
    r.d = cold c n → r.a = n-labels c n → Location r F g G pc (W n L) →
    ColdConsumer.Invoice r F g G pc P (F+a.direct n L) (a.digits n L) (D n L)
  shifted : ∀ {m n : ℕ} (r : Data m n) (L F g G pc : ℕ), ListData.Bounds c r L →
    r.d = hot c n → r.a = table n → Location r F g G pc (W n L) →
    WarmConsumer.Priced P r F g G pc (a.hot n L) (H n L)

def address (a : Grants) (c : Schedule) (S Z : Program) :=
  WarmConsumer.digits (activeBits (a.plan c) c S Z)

theorem address_rate (fit : Fits c ρ δ) (h : Bounded a) (S Z : Program) :
    HasRate (address a c S Z) 0 :=
  WarmConsumer.digits_rate (active_rate (h.valid fit) fit S Z)

theorem PaidLists.cold_input (pay : PaidLists c (compile c S Z) a (address a c S Z) D H) :
    ColdLists a c S Z D := by
  intro m n A t x us q L live F fields matrix target moves g G pc r pos
  obtain ⟨_,_,_,ceiling,host⟩ := active_le (a.plan c) c S Z n L
  have site : Location r F g G pc (address a c S Z n L) :=
    ⟨pos.fields,pos.matrix,pos.target,pos.moves,pos.columns,pos.cache,
      pos.cursor.trans (ceiling.trans (Nat.le_add_right ..)),
      (Nat.size_le_size pos.code).trans (host.trans (Nat.le_add_right ..))⟩
  have data : ListData.Bounds c r L := cold_data live fields matrix target moves
  have b := pay.direct r L F g G pc data rfl rfl site
  have digits : a.digits n L ≤ (a.plan c).width n L :=
    (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  exact b.mono le_rfl digits le_rfl

theorem PaidLists.hot_input (pay : PaidLists c (compile c S Z) a (address a c S Z) D H)
    (U : Cost) : Hot a c S Z U H := by
  intro m n main A t full x hx us hu u coldMem q hotMem w p f L _ _ _ _ side r eq F g G layout sz
  have bounds : ListData.Bounds c r L := by
    rw [eq]
    exact hot_data main full hx hu coldMem hotMem w p f side
  have loc : Location r F g G (HotPair.listPC side
      (RoundStack.pairedPC (slots c Z) (RoundStart.start S)+820)+24) (address a c S Z n L) :=
    ⟨Nat.le_of_add_right_le layout.fieldsEnd,Nat.le_of_add_right_le layout.matrixEnd,
      Nat.le_of_add_right_le layout.targetEnd,Nat.le_of_add_right_le layout.movesEnd,
      Nat.le_of_add_right_le layout.columnsEnd,Nat.le_of_add_right_le layout.cacheEnd,
      sz.cursor,sz.site⟩
  exact pay.shifted r L F g G _ bounds (by rw [eq];rfl) (by rw [eq];rfl) loc

def ListRates : Prop :=
  ∀ {c : Schedule} {ρ δ : ℝ}, Fits c ρ δ →
    ∃ a : Grants, Bounded a ∧ ∀ (P : Program) (W : Cost), HasRate W 0 →
    ∃ D H : Cost, HasRate D (1-alpha c) ∧ HasRate H (1-gamma c) ∧ PaidLists c P a W D H

theorem apply_rates (pay : ListRates) : ListEstimates := by
  intro c S Z ρ δ fit hs _
  obtain ⟨a,alloc,work⟩ := pay fit
  obtain ⟨D,H,h₁,h₂,done⟩ := work (compile c S Z) (address a c S Z) (address_rate fit alloc S Z)
  exact ⟨a,D,H,alloc,h₁,h₂,done.cold_input,done.hot_input (Rect.cost hs)⟩

theorem from_rates (pay : ListRates) : Public.QuantitativeReduction compile :=
  from_lists (apply_rates pay)

#print axioms address_rate
#print axioms PaidLists.cold_input
#print axioms PaidLists.hot_input
#print axioms apply_rates
#print axioms from_rates
end CVPRelease.ReleaseImage
