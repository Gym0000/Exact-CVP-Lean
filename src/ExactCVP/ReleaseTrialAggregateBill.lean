import ExactCVP.ReleaseTrialFold
import ExactCVP.ReleaseTrialGate
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseCursorBound
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseFinishRate

/-!
# Separate prices on the chronological request table

The public parameters are the rank and the original CVP wire length. The
two occurrence bounds used below are for one filtered axis and for the
product of the two axes. The direct price never pays for a repetition.
-/

namespace CVPRelease.TrialAggregate

open CVP.Parameters (Schedule Cost Fits HasRate alpha beta gamma cold hot)
open LinftySVP.Algorithm (Program Memory State)
open Spec (Basis Coeff cvpBits)
open TrialFold (Fees fee bill plan)
open LinkRate (const_rate scale_rate mul_zero_rate)

/-- The four fields may all vary with the two public parameters. -/
structure Tariff where
  direct : Cost
  trial : Cost
  fallback : Cost
  done : Cost

def Tariff.fees (p : Tariff) (n L : ℕ) : Fees :=
  ⟨p.direct n L, p.trial n L, p.fallback n L, p.done n L⟩

structure Rates (p : Tariff) (d h f e : ℝ) : Prop where
  direct : HasRate p.direct d
  trial : HasRate p.trial h
  fallback : HasRate p.fallback f
  done : HasRate p.done e

def Timed (c : Schedule) (p : Tariff) : Prop :=
  Rates p (1 - alpha c) (1 - gamma c) 0 0

def FiniteRates (p : Tariff) : Prop := ∃ d h f e, Rates p d h f e

def copies (c : Schedule) (n : ℕ) := GridSolve.blockSize c n * 4

def envelope (c : Schedule) (p : Tariff) : Cost := fun n L =>
  InputBounds.W L * p.direct n L +
    (p.fallback n L + InputBounds.W L * (copies c n * p.trial n L)) + p.done n L

variable {c : Schedule} {ρ δ d h f e r : ℝ} {p : Tariff}
  {m n L X Y a b N base : ℕ} {u : Memory} {A B : Basis m n}
  {t : Fin m → ℚ} {S : Program} {U : Cost} {x : Greedy.Tapes n}

theorem copies_rate (fit : Fits c ρ δ) :
    HasRate (fun n _ => copies c n) (beta c) :=
  mul_zero_rate (scale_rate 32 (JoinEnvelope.labels_rate fit)) (const_rate 4)

theorem envelope_rate (fit : Fits c ρ δ) (hp : Rates p d h f e)
    (hd : d ≤ r) (hh : beta c + h ≤ r) (hf : f ≤ r) (he : e ≤ r) :
    HasRate (envelope c p) r := by
  have coldPrice := InputBounds.W_rate.mul hp.direct
  have hotPrice := InputBounds.W_rate.mul ((copies_rate fit).mul hp.trial)
  rw [zero_add] at coldPrice hotPrice
  exact ((coldPrice.raise hd).add ((hp.fallback.raise hf).add
    (hotPrice.raise hh))).add (hp.done.raise he)

theorem Timed.rate (hp : Timed c p) (fit : Fits c ρ δ) :
    HasRate (envelope c p) (1 - alpha c) :=
  envelope_rate fit hp le_rfl (by linarith only [fit.margins.trials])
    (sub_nonneg.mpr fit.alpha_lt_one.le) (sub_nonneg.mpr fit.alpha_lt_one.le)

theorem FiniteRates.rate (hp : FiniteRates p) (fit : Fits c ρ δ) :
    ∃ r, HasRate (envelope c p) r := by
  obtain ⟨d,h,f,e,hp⟩ := hp
  exact ⟨max (max d (beta c + h)) (max f e),
    envelope_rate fit hp (by simp) (by simp) (by simp) (by simp)⟩

/-- No need to divide by a count, even when either axis or the block is empty. -/
theorem bill_le (p : Tariff) (c : Schedule) (n : ℕ)
    (left : a ≤ InputBounds.W L) (pairs : a*b ≤ InputBounds.W L)
    (reps : N ≤ copies c n) :
    bill (p.fees n L) a b N ≤ envelope c p n L := by
  rw [bill, ← Nat.mul_assoc a b]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ left)
    (Nat.add_le_add_left (Nat.mul_le_mul pairs (Nat.mul_le_mul_right _ reps)) _)) _

def lowCount (A : Basis m n) (c : Schedule) :=
  (GridSolve.positions A (cold c n)).length

def highCount (A : Basis m n) (c : Schedule) :=
  (GridSolve.positions A (hot c n)).length

theorem grid_bill (g : InputBounds.GridBounds A L) (p : Tariff) (c : Schedule) :
    bill (p.fees n L) (lowCount A c) (highCount A c) (copies c n) ≤ envelope c p n L :=
  bill_le p c n (g.filtered _) (g.pairs _ _) le_rfl

theorem replay_grid (full : LinearIndependent ℚ B.col) (t : Fin m → ℚ)
    (hx : x ∈ (Greedy.history B (Driver.rounds n) S U n).support) :
    InputBounds.GridBounds (Greedy.replay B x n).basis (cvpBits B t).length :=
  ((InputBounds.all_histories full t hx).2 n).grid

theorem supported_bill (full : LinearIndependent ℚ B.col) (t : Fin m → ℚ)
    (hx : x ∈ (Greedy.history B (Driver.rounds n) S U n).support)
    (p : Tariff) (c : Schedule) :
    let A := (Greedy.replay B x n).basis
    let L := (cvpBits B t).length
    bill (p.fees n L) (lowCount A c) (highCount A c) (GridSolve.blockSize c n * 4) ≤
      envelope c p n L :=
  grid_bill (replay_grid full t hx) p c

/-- The order and multiplicity are those in the returned memory. -/
theorem table_prices (tab : TurnTable.Result X a Y b N base u) (w : Fees) :
    ((TurnTable.read u).map (fee w)).sum + w.done = bill w a b N := by
  rw [tab.read_eq, TrialFold.prices]

theorem plan_price (tab : TurnTable.Result X a Y b N base u)
    (P : Program) (A : Basis m n) (t : Fin m → ℚ) (v : Memory) (search : Warm.Search n PMF)
    (w : Fees) (input : TrialFold.Ready n) (finish : TrialFold.End n) :
    (plan P A t v u search w input finish).price (TurnTable.read u) = bill w a b N :=
  table_prices tab w

theorem plan_bound (g : InputBounds.GridBounds A L)
    (tab : TurnTable.Result X (lowCount A c) Y (highCount A c) (copies c n) base u)
    (P : Program) (t : Fin m → ℚ) (v : Memory) (search : Warm.Search n PMF)
    (p : Tariff) (input : TrialFold.Ready n) (finish : TrialFold.End n) :
    (plan P A t v u search (p.fees n L) input finish).price (TurnTable.read u) ≤
      envelope c p n L :=
  (plan_price tab ..).trans_le (grid_bill g p c)

theorem widen {α : Type} {P : Program} {s : State} {k k' : ℕ}
    {law : PMF α} {out : α → State → Prop} {μ : PMF (Flow.Exit α)}
    (path : FlagImage.Stage P s k law out μ) (le : k ≤ k') :
    FlagImage.Stage P s k' law out μ :=
  ⟨path.segment.weaken le, path.law, fun z hz =>
    ⟨(path.post z hz).1, (path.post z hz).2.trans (Nat.add_le_add_left le _)⟩⟩

/-- Client for existing fixed-price implementations of the chronological fold. -/
theorem execute (g : InputBounds.GridBounds A L)
    (tab : TurnTable.Result X (lowCount A c) Y (highCount A c) (copies c n) base u)
    (P : Program) (t : Fin m → ℚ) (v : Memory) (search : Warm.Search n PMF)
    (p : Tariff) (input : TrialFold.Ready n) (finish : TrialFold.End n)
    (impl : (plan P A t v u search (p.fees n L) input finish).Implementation)
    (z : State) (entry : input (TurnTable.read u) none z) :
    ∃ μ, FlagImage.Stage P z (envelope c p n L)
      ((FirstFold.seqP (TurnTable.actions u (GridArgs.directCall A t RecPlan.fair v)
        (fun q => GridArgs.hotTrial A t RecPlan.fair v search (GridArgs.margin v q)) 0)).map
          (CleanList.choose A t)) finish μ := by
  obtain ⟨μ,run⟩ := TrialFold.execute P A t v u search _ input finish impl z entry tab
  exact ⟨μ, widen run (grid_bill g p c)⟩

#print axioms Tariff.fees
#print axioms copies
#print axioms envelope
#print axioms copies_rate
#print axioms bill_le
#print axioms grid_bill
#print axioms replay_grid
#print axioms table_prices
#print axioms plan_price
#print axioms widen
#print axioms envelope_rate
#print axioms Timed.rate
#print axioms FiniteRates.rate
#print axioms supported_bill
#print axioms plan_bound
#print axioms execute

end CVPRelease.TrialAggregate
