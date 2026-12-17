import ExactCVP.ReleaseImagePaired
import ExactCVP.ReleaseWarmConsumerPlan
import ExactCVP.ReleaseColdConsumerReduction

/-! # Uniform list prices suffice for the concrete compiler

Each request has one field arrangement, one set of physical array
locations and a fixed continuation address. All of the surrounding
allocation and control overhead is accounted for below.
-/
namespace CVPRelease.ReleaseImage
open LinftySVP.Algorithm (Program State)
open CVP.Parameters (Schedule Cost Fits HasRate alpha gamma)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open GridRAM (PairAt)
open RoundStart (capacity)
open HotSetup (finish)
open WarmConsumer (Uniform)
open TrialStock (atReg)

variable {m n K F : ℕ} {a : Grants} {c : Schedule} {ρ δ : ℝ} {D H U : Cost}
    {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n} {us : List (Coeff n)}
    {z s v : State} {S Z : Program} {T : ℕ → ℕ}

def Hot (a : Grants) (c : Schedule) (S Z : Program) (U H : Cost) : Prop :=
  Uniform (compile c S Z) S U c (RoundStack.pairedPC (slots c Z) (RoundStart.start S)) (activeBits (a.plan c) c S Z) a.hot H

def ColdLists (a : Grants) (c : Schedule) (S Z : Program) (D : Cost) : Prop :=
  ColdConsumer.PerList (a.plan c) c (compile c S Z) a.direct D

theorem warm_budget {P : Program} {W grant : Cost} {pc width G : ℕ}
    {growth : TrialFold.Fees} {u q : Grid.Width} {tag : TapeRAM.Tape n}
    (fit : Fits c ρ δ) (h : Source c A t x us z)
    (hx : x ∈ (Greedy.history A (Driver.rounds n) S U n).support)
    (moves : us ∈ (ForestInput.moving (current A x) RecPlan.fair (NetCall.service S U) c 4).support)
    (hot : Uniform P S U c pc W grant H)
    (hu : u ∈ TrialTable.coldPairs (current A x) c)
    (hq : q ∈ TrialTable.hotPairs (current A x) c)
    (e : RoundStack.Start P (RoundStart.core c A t x z Z T width G growth)
      (HotPair.program c Z) pc F growth.trial s)
    (pair : PairAt s.mem 152 q) (margin : PairAt s.mem 154 (CVP.Parameters.labels c n*u.1,u.2))
    (ready : HotSetup.Ready true s (atReg z.mem 239) (F+38) (cvpBits (current A x) t).length
      (current A x) t tag v)
    (within : (WarmConsumer.top (F+38) m n (grant n (cvpBits A t).length)).size ≤ W n (cvpBits A t).length)
    (pcLe : pc.size ≤ W n (cvpBits A t).length) :
    let L := (cvpBits A t).length
    HotPair.Budget P (current A x) t tag (atReg z.mem 239) (F+38)
      (hotArgs c n us.length F u q) us v.pc (WarmConsumer.time W H n L) (grant n L) := by
  have prices := hot.at_start h hx moves hu hq e ready within
  exact WarmConsumer.budget fit h hu hq e pair margin ready within pcLe prices

theorem area_width (hist : History A t S U x us c)
    (h : Source c A t x us z) {T : ℕ → ℕ} (e : Active a c S Z T A t x z F s) :
    let L := (cvpBits A t).length
    (WarmConsumer.top (F+38) m n (a.hot n L)).size ≤ activeBits (a.plan c) c S Z n L := by
  intro L
  have le := (room a c (n:=n) hist.facts.original.rows F).1
  have sub : HotPair.allowance (finish (F+38) m n) (a.hot n L) ≤ F+(a.plan c).hotCells n L :=
    ((Nat.le_add_right _ 1).trans (Nat.le_add_right ..)).trans le
  exact (Nat.size_le_size sub).trans (h.live_width e).2.2

theorem position_width (a : Grants) (c : Schedule) (Z : Program) (n L : ℕ)
    (loc : z.pc = RoundStart.start S) :
    (atPair c Z z).size ≤ activeBits (a.plan c) c S Z n L := by
  have before : atPair c Z z ≤ (compile c S Z).length :=
    (Nat.le_add_right _ 820).trans ((Nat.le_add_right _ 20979).trans
      ((Nat.le_add_right _ 18).trans (atPair_le c Z loc)))
  exact (Nat.size_le_size before).trans (active_le (a.plan c) c S Z n L).2.2.2.2

theorem specialize (loc : z.pc = RoundStart.start S) (hot : Hot a c S Z U H) :
    Uniform (compile c S Z) S U c (atPair c Z z) (activeBits (a.plan c) c S Z) a.hot H := by
  rw [atPair,loc];exact hot

theorem support_cast (hist : History A t S U x us c) :
    us ∈ (ForestInput.moving (current A x) RecPlan.fair (NetCall.service S U) c 4).support :=
  Eq.mp (congrArg
    (fun B : Basis m n => us ∈ (ForestInput.moving B RecPlan.fair (NetCall.service S U) c 4).support)
    (show (replay A x n).basis = current A x from rfl)) hist.moves

theorem opened_call (e : Active a c S Z T A t x z F s) :
    let p := a.plan c
    let L := (cvpBits A t).length
    RoundStack.Start (compile c S Z)
      (RoundStart.core c A t x z Z T (p.width n L) (capacity z.mem (p.growth n L)) (p.growth n L))
      (HotPair.program c Z) (atPair c Z z) F (p.growth n L).trial s := e

theorem warm_lists (fit : Fits c ρ δ) (hist : History A t S U x us c)
    (h : Source c A t x us z) (loc : z.pc = RoundStart.start S) (hot : Hot a c S Z U H)
    (T : ℕ → ℕ) :
    WarmLists a c S Z T A t x us z (WarmConsumer.time (activeBits (a.plan c) c S Z) H) := by
  intro F s u q hu hq e pair _ margin w v ready
  have cap := area_width hist h e
  have ptr := position_width a c Z n (cvpBits A t).length loc
  have terms : Uniform (compile c S Z) S U c (atPair c Z z) (activeBits (a.plan c) c S Z) a.hot H :=
    specialize loc hot
  exact warm_budget (W:=activeBits (a.plan c) c S Z) (grant:=a.hot) (H:=H) (pc:=atPair c Z z)
    (T:=T) (Z:=Z) (growth:=(a.plan c).growth n (cvpBits A t).length)
    fit h hist.pre (support_cast hist) terms hu hq (opened_call e) pair margin ready cap ptr

def hotTime (a : Grants) (c : Schedule) (S Z : Program) (K : ℕ) (H : Cost) :=
  pairedCost a c S Z K (WarmConsumer.time (activeBits (a.plan c) c S Z) H)

def coldTime (a : Grants) (c : Schedule) (S Z : Program) (D : Cost) :=
  ColdConsumer.price (a.plan c) c (compile c S Z) D

theorem trial_rates (fit : Fits c ρ δ) (valid : Bounded a) (S Z : Program) (K : ℕ)
    (direct : HasRate D (1-alpha c)) (warm : HasRate H (1-gamma c)) :
    HasRate (coldTime a c S Z D) (1-alpha c) ∧ HasRate (hotTime a c S Z K H) (1-gamma c) :=
  ⟨ColdConsumer.price_rate (valid.valid fit) fit _ direct,
    paired_rate valid fit S Z K (WarmConsumer.time_rate fit
      (active_rate (valid.valid fit) fit S Z) warm)⟩

theorem both (fit : Fits c ρ δ) (valid : Bounded a)
    (hist : History A t S U x us c) (h : Source c A t x us z) (loc : z.pc = RoundStart.start S)
    (direct : ColdLists a c S Z D) (warm : Hot a c S Z U H) (T : ℕ → ℕ) (K : ℕ) :
    PerTrial (a.plan c) c S Z T K (coldTime a c S Z D) (hotTime a c S Z K H) A t x us z :=
  ⟨ColdConsumer.cold_of_perList (p:=a.plan c) (grant:=a.direct) rfl direct h
    hist.pre hist.moves Z T (RoundStack.directPC z.pc),
   paired_bound fit valid hist h loc (warm_lists fit hist h loc warm T) K⟩

def ListEstimates : Prop :=
  ∀ {c : Schedule} {S Z : Program} {ρ δ : ℝ}, Fits c ρ δ →
    ∀ hs : Spec.ExactSVP S ρ, Spec.Triangle Z δ →
    ∃ (a : Grants) (D H : Cost), Bounded a ∧ HasRate D (1-alpha c) ∧ HasRate H (1-gamma c) ∧
      ColdLists a c S Z D ∧ Hot a c S Z (Rect.cost hs) H

theorem local_of_lists (work : ListEstimates) : LocalEstimates := by
  intro c S Z ρ δ fit hs hz T K _ _ _
  obtain ⟨a,D,H,valid,hd,hh,d,h⟩ := work fit hs hz
  obtain ⟨direct,hot⟩ := trial_rates fit valid S Z K hd hh
  refine ⟨a.plan c,_,_,valid.valid fit,direct,hot,?_⟩
  intro m n A t x hx us hu z src loc
  exact both fit valid ⟨src.stock.full,Regime.runs_iff.mp src.stock.main,hx,hu⟩ src loc d h T K

theorem from_lists (work : ListEstimates) : Public.QuantitativeReduction compile :=
  from_local (local_of_lists work)

#print axioms warm_budget
#print axioms support_cast
#print axioms opened_call
#print axioms warm_lists
#print axioms trial_rates
#print axioms both
#print axioms local_of_lists
#print axioms from_lists
end CVPRelease.ReleaseImage
