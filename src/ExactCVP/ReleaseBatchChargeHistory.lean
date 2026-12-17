import ExactCVP.ReleaseBatchChargePrice

/-!
# Charges along an adaptive history

The sums run over the original columns. Each summand uses the projected
request on that path, with the repetition count of the original driver.
-/

namespace CVPRelease.BatchCharge

open Spec (Basis Coeff cvpBits svpBits)
open CVP.Parameters (Cost HasRate Schedule gamma)
open LinftySVP.Algorithm (Program)
open InputBounds (History Input requestLength requestLength_eq clock clock_le drawLimit drawBudget)
open SvcRate (SmallBits)

variable {m n L : ℕ} {B : Basis m n} {t : Fin m → ℚ} {x : Greedy.Tapes n}
  {S Z : Program} {U F P I : Cost} {ρ δ : ℝ} {c : Schedule}

/-- Fuel for the complete sequence of batch intervals. -/
def totalTicks (B : Basis m n) (x : Greedy.Tapes n) (U : Cost) : ℕ :=
  ShortBits.sumNat fun i : Fin n =>
    let l := requestLength (Greedy.query B x i)
    Dyn.ticks (n-i.val) l (U (n-i.val) l) (Driver.rounds n)

/-- Each batch can have its own placement, possibly chosen from the
history. The underlying text has one copy of the guest call site. -/
def totalPrice (B : Basis m n) (x : Greedy.Tapes n) (S : Program) (U : Cost)
    (f p pc : Fin n → ℕ) : ℕ :=
  ShortBits.sumNat fun i : Fin n =>
    let l := requestLength (Greedy.query B x i)
    batchPrice (f i) (p i) (pc i) S.length (Driver.rounds n) (n-i.val) l (U (n-i.val) l)

theorem totalTicks_eq (B : Basis m n) (x : Greedy.Tapes n) (U : Cost) :
    totalTicks B x U = ∑ i : Fin n,
      let l := (svpBits (Greedy.query B x i)).length
      Dyn.ticks (n-i.val) l (U (n-i.val) l) (Driver.rounds n) := by
  simp only [totalTicks, ShortBits.sumNat_eq, requestLength_eq]

theorem totalPrice_eq (B : Basis m n) (x : Greedy.Tapes n) (S : Program) (U : Cost)
    (f p pc : Fin n → ℕ) :
    totalPrice B x S U f p pc = ∑ i : Fin n,
      let l := (svpBits (Greedy.query B x i)).length
      Dyn.price (f i) (p i) (pc i) S.length (Driver.rounds n) (n-i.val) l (U (n-i.val) l) := by
  simp only [totalPrice, ShortBits.sumNat_eq, requestLength_eq, batchPrice_eq]

theorem ticks_le_price (B : Basis m n) (x : Greedy.Tapes n) (S : Program) (U : Cost)
    (f p pc : Fin n → ℕ) :
    totalTicks B x U ≤ totalPrice B x S U f p pc := by
  rw [totalTicks_eq, totalPrice_eq]
  exact Finset.sum_le_sum fun _ _ => Dyn.ticks_le ..

/-- The stored tape has exactly the loop count. The clock maximum is
used only in the upper bound, after evaluating the actual guest charge. -/
theorem batch (path : History B S U x L) (i : Fin n) {f p pc : ℕ}
    (hf : f ≤ F n L) (hp : p ≤ P n L) (hi : pc ≤ I n L) :
    let r := n-i.val
    let l := (svpBits (Greedy.query B x i)).length
    let k := Driver.rounds n
    let b := U r l
    (x i).length = k ∧ b ≤ clock U n L ∧
    Dyn.ticks r l b k ≤ Dyn.price f p pc S.length k r l b ∧
    Dyn.price f p pc S.length k r l b ≤ batchBudget S U F P I n L :=
  ⟨(path.realized i).1, clock_le U (Nat.sub_le ..) (path.steps i).request.length,
    Dyn.ticks_le .., batch_le S U hf hp hi (Nat.sub_le ..) (path.steps i).request.length⟩

theorem total_le (path : History B S U x L) (f p pc : Fin n → ℕ)
    (hf : ∀ i, f i ≤ F n L) (hp : ∀ i, p i ≤ P n L) (hi : ∀ i, pc i ≤ I n L) :
    totalPrice B x S U f p pc ≤ budget S U F P I n L := by
  rw [totalPrice_eq]
  calc
    _ ≤ ∑ _i : Fin n, batchBudget S U F P I n L :=
      Finset.sum_le_sum fun i _ => (batch path i (hf i) (hp i) (hi i)).2.2.2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, budget]

/-- This interface takes a supported history directly. The public length
includes the original target even though preprocessing only changes B. -/
theorem history_support (hB : LinearIndependent ℚ B.col) (t : Fin m → ℚ)
    (hx : x ∈ (Greedy.history B (Driver.rounds n) S U n).support)
    (f p pc : Fin n → ℕ) (hf : ∀ i, f i ≤ F n (cvpBits B t).length)
    (hp : ∀ i, p i ≤ P n (cvpBits B t).length) (hi : ∀ i, pc i ≤ I n (cvpBits B t).length) :
    totalTicks B x U ≤ totalPrice B x S U f p pc ∧
    totalPrice B x S U f p pc ≤ budget S U F P I n (cvpBits B t).length :=
  ⟨ticks_le_price .., total_le (InputBounds.history_bounds hB t hx) f p pc hf hp hi⟩

/-- A supported final answer determines a nonempty set of preprocessing
histories. Retain a witness jointly supported with the continuation. -/
theorem driver_support (hB : LinearIndependent ℚ B.col) (t : Fin m → ℚ)
    {T : ℕ → ℕ} {z : Coeff n} (hz : z ∈ (Driver.law c S Z U T B t).support)
    (F P I : Cost) :
    let L := (cvpBits B t).length
    ∃ x ∈ (Greedy.history B (Driver.rounds n) S U n).support,
      History B S U x L ∧
      z ∈ (Services.after RecPlan.fair (Services.oneSVP S U) (Services.oneZWT Z T)
        c t (Greedy.replay B x n)).support ∧
      ∀ f p pc : Fin n → ℕ, (∀ i, f i ≤ F n L) → (∀ i, p i ≤ P n L) → (∀ i, pc i ≤ I n L) →
        totalTicks B x U ≤ totalPrice B x S U f p pc ∧
        totalPrice B x S U f p pc ≤ budget S U F P I n L := by
  obtain ⟨s, _, bounds, after⟩ := InputBounds.driver_support hB t hz
  obtain ⟨x, hx, eq, path⟩ := bounds.path
  exact ⟨x, hx, path, eq.symm ▸ after, fun f p pc hf hp hi =>
    ⟨ticks_le_price .., total_le path f p pc hf hp hi⟩⟩

/-- The two phases use different code. The movement term retains the
single decoded price per issued plan and the original draw multiplicity. -/
def serviceBudget (c : Schedule) (S : Program) (U F P I : Cost) : Cost :=
  fun n L => budget S U F P I n L + drawBudget c n L * InputBounds.price S U F P I n L

theorem serviceBudget_rate (fit : CVP.Parameters.Fits c ρ δ) (hr : 0 ≤ ρ)
    (hu : HasRate U ρ) (hf : SmallBits F) (hp : SmallBits P) (hi : SmallBits I) (S : Program) :
    HasRate (serviceBudget c S U F P I) (1 - gamma c) := by
  have poly := LinkRate.mul_zero_rate
    (CVP.Parameters.constant_one.add (LinkRate.scale_rate 32 InputBounds.W_rate)) InputBounds.W_rate
  have mov := (SvcRate.regeneration_rate fit poly (InputBounds.price_rate hr hu hf hp hi S)).raise
    (SvcRate.regeneration_margin fit).le
  have le : ρ ≤ 1 - gamma c := by linarith only [fit.preprocessing, fit.gamma_bounds.1]
  exact ((budget_rate hr hu hf hp hi S).raise le).add mov

/-- Joint bound for the actual prepared plans at the reached basis. There
is no independence condition between the history, tapes and placements. -/
theorem service_prices (path : History B S U x L) (orig : Input B t L) (c : Schedule)
    (f p pc : Fin n → ℕ) (hf : ∀ i, f i ≤ F n L) (hp : ∀ i, p i ≤ P n L)
    (hi : ∀ i, pc i ≤ I n L) (a : ℕ) (ha : a ≤ drawLimit (Greedy.replay B x n).basis c)
    (tapes : Fin a → NetTape.Tape n (Moves.height (Greedy.replay B x n).basis
      (Moves.gridExponent (Greedy.replay B x n).basis)))
    (g q idx : Fin a → ℕ) (hg : ∀ i, g i ≤ F n L) (hq : ∀ i, q i ≤ P n L)
    (hj : ∀ i, idx i ≤ I n L) :
    let A := (Greedy.replay B x n).basis
    totalPrice B x S U f p pc +
      (∑ i, SvcRate.planPrice S U (g i) (q i) (idx i)
        (NetTape.prepare A (Moves.height A (Moves.gridExponent A)) (tapes i))) ≤
      serviceBudget c S U F P I n L :=
  Nat.add_le_add (total_le path f p pc hf hp hi)
    ((orig.beforeTables (path.states n)).draw_prices c S U ha tapes g q idx hg hq hj)

#print axioms totalTicks
#print axioms totalPrice
#print axioms totalTicks_eq
#print axioms totalPrice_eq
#print axioms ticks_le_price
#print axioms batch
#print axioms total_le
#print axioms history_support
#print axioms driver_support
#print axioms serviceBudget
#print axioms serviceBudget_rate
#print axioms service_prices

end CVPRelease.BatchCharge
