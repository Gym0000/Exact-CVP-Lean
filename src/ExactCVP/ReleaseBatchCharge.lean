import ExactCVP.ReleaseDynRate
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseInputBoundsService
import ExactCVP.ReleaseBatchChargeBoundary

/-!
# Fixed-code SVP amplification on the original CVP wire

* `release` gives the uniform rate and both actual sums on every supported
  history. `budget_eq` displays the bound using the original rank and
  length. Only binary widths of the three address envelopes need rate zero.
* `history_support` and `driver_support` consume the two support premises
  directly. `service_support` also charges the prepared movement plans.
* `price_eq` and `ticks_eq` expose every component of the runtime loop.
  `pathTotal` refines the price with the observed replies and countdown.
* `placed_history` gives physical segments and matching exits at arbitrary
  placements. `physical_totals` bounds all exits of any such complete batches.
  `Execution.row` and `Iteration.store` recover the actual row writer,
  its write prefix, frame, cost and following branch.
* `entries` gives adjacent-buffer witnesses with arbitrary scratch contents.
  `Boundary.failed_execution` uses them on both ranks of a failed reduction.

The bounds cover the indicated service intervals. Preparing requests,
selecting winners and updating the basis are separate host operations.
-/

namespace CVPRelease.BatchCharge

open Spec (Basis svpBits cvpBits)
open CVP.Parameters (Cost HasRate Schedule)
open LinftySVP.Algorithm (Program)
open InputBounds (History W clock drawLimit)
open SvcRate (SmallBits)

variable {m n L : ℕ} {B : Basis m n} {x : Greedy.Tapes n}
  {S : Program} {U F P I : Cost} {ρ : ℝ}

/-- The outer multiplier counts cuts. All repetition and return costs
are internal to the single fixed-site price. -/
theorem budget_eq (S : Program) (U F P I : Cost) (n L : ℕ) :
    budget S U F P I n L =
      n * Dyn.price (F n L) (P n L) (I n L) S.length (Driver.rounds n)
        n (W L) (clock U n L) := by
  rw [budget, batchBudget_eq]

/-- The decoder subcharge is evaluated at its relocated PC. Each reply,
including none, contributes one complete call to the observed list. -/
theorem decoder_le_path {r : ℕ} (f p pc size l b : ℕ) (os : SVPBoost.Tape r) :
    os.length * Decode.price f p (pc+2) size l b ≤ pathPrice f p pc size l b os := by
  refine le_trans ?_ (Nat.le_add_left _ (SVPBoost.blockPrice f (pc+2) * 2))
  induction os with
  | nil => simp [loopPrice]
  | cons o os ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, loopPrice, turnPrice_eq]
    exact Nat.add_le_add ((Nat.le_add_right ..).trans (Nat.le_add_right ..)) ih

/-- The entire guest allowance at the actual reduced arguments is included
in the batch bill, even before replacing the countdown by its upper bound. -/
theorem guest_le_pathTotal (path : History B S U x L) (f p pc : Fin n → ℕ) :
    (∑ i : Fin n, Driver.rounds n * U (n-i.val) (svpBits (Greedy.query B x i)).length) ≤
      pathTotal B x S U f p pc := by
  rw [pathTotal_eq]
  apply Finset.sum_le_sum
  intro i _
  let l := (svpBits (Greedy.query B x i)).length
  have le := SvcRate.guest_le_price (f i) (p i) (pc i+2) S.length l (U (n-i.val) l)
  rw [← (path.realized i).1]
  exact (Nat.mul_le_mul_left _ le).trans (decoder_le_path _ _ _ _ _ _ _)

/-- No rate assumption is needed to charge one path. The only use of the
maximum guest clock is on the right of the final inequality. -/
theorem history_prices (path : History B S U x L) (f p pc : Fin n → ℕ)
    (hf : ∀ i, f i ≤ F n L) (hp : ∀ i, p i ≤ P n L) (hi : ∀ i, pc i ≤ I n L) :
    let k := Driver.rounds n
    let l := fun i => (svpBits (Greedy.query B x i)).length
    let ticks := ∑ i : Fin n, Dyn.ticks (n-i.val) (l i) (U (n-i.val) (l i)) k
    let price := ∑ i : Fin n,
      Dyn.price (f i) (p i) (pc i) S.length k (n-i.val) (l i) (U (n-i.val) (l i))
    ticks ≤ pathTotal B x S U f p pc ∧ pathTotal B x S U f p pc ≤ price ∧
    price ≤ budget S U F P I n L := by
  simpa only [totalTicks_eq, totalPrice_eq] using
    And.intro (ticks_le_pathTotal path f p pc)
      (And.intro (pathTotal_le path f p pc) (total_le path f p pc hf hp hi))

/-- A uniform bound on all supported adaptive histories on the public
input. The code length is independent of the repetition count. Both
sums include the last test of every nonempty batch. -/
theorem release (S : Program) (hr : 0 ≤ ρ) (hu : HasRate U ρ)
    (hF : SmallBits F) (hP : SmallBits P) (hI : SmallBits I) :
    HasRate (budget S U F P I) ρ ∧
    (∀ pc, (Dyn.program pc S).length = 137 + 16*S.length) ∧
    ∀ {m n : ℕ} {B : Basis m n} (t : Fin m → ℚ), LinearIndependent ℚ B.col →
      ∀ x ∈ (Greedy.history B (Driver.rounds n) S U n).support,
        ∀ f p pc : Fin n → ℕ,
        let L := (cvpBits B t).length
        let k := Driver.rounds n
        let l := fun i => (svpBits (Greedy.query B x i)).length
        let ticks := ∑ i : Fin n, Dyn.ticks (n-i.val) (l i) (U (n-i.val) (l i)) k
        let price := ∑ i : Fin n,
          Dyn.price (f i) (p i) (pc i) S.length k (n-i.val) (l i) (U (n-i.val) (l i))
        (∀ i, f i ≤ F n L) → (∀ i, p i ≤ P n L) → (∀ i, pc i ≤ I n L) →
          ticks ≤ pathTotal B x S U f p pc ∧ pathTotal B x S U f p pc ≤ price ∧
          price ≤ budget S U F P I n L := by
  refine ⟨budget_rate hr hu hF hP hI S, fun pc => Dyn.length pc S, ?_⟩
  intro m n B t hB x hx f p pc L k l ticks price hf hp hi
  exact history_prices (InputBounds.history_bounds hB t hx) f p pc hf hp hi

/-- The wire-level joint consumer. The count bound is evaluated on the
basis reached by this same history, and each draw pays its own plan price.
The corresponding rate is given by `serviceBudget_rate`. -/
theorem service_support (hB : LinearIndependent ℚ B.col) (t : Fin m → ℚ)
    (hx : x ∈ (Greedy.history B (Driver.rounds n) S U n).support)
    (c : Schedule) (f p pc : Fin n → ℕ)
    (a : ℕ) (ha : a ≤ drawLimit (Greedy.replay B x n).basis c)
    (tapes : Fin a → NetTape.Tape n (Moves.height (Greedy.replay B x n).basis
      (Moves.gridExponent (Greedy.replay B x n).basis)))
    (g q idx : Fin a → ℕ) :
    let L := (cvpBits B t).length
    let A := (Greedy.replay B x n).basis
    (∀ i, f i ≤ F n L) → (∀ i, p i ≤ P n L) → (∀ i, pc i ≤ I n L) →
    (∀ i, g i ≤ F n L) → (∀ i, q i ≤ P n L) → (∀ i, idx i ≤ I n L) →
    (∑ i : Fin n, let l := (svpBits (Greedy.query B x i)).length
      Dyn.price (f i) (p i) (pc i) S.length (Driver.rounds n) (n-i.val) l (U (n-i.val) l)) +
    (∑ i, SvcRate.planPrice S U (g i) (q i) (idx i)
      (NetTape.prepare A (Moves.height A (Moves.gridExponent A)) (tapes i))) ≤
    serviceBudget c S U F P I n L := by
  intro L A hf hp hi hg hq hj
  rw [← totalPrice_eq]
  exact service_prices (InputBounds.history_bounds hB t hx) (InputBounds.input hB t) c
    f p pc hf hp hi a ha tapes g q idx hg hq hj

#print axioms Dyn.program
#print axioms SVPBoost.saveText
#print axioms SVPBoost.reloadText
#print axioms Decode.text
#print axioms ShotStore.text
#print axioms ShotStore.shotCode
#print axioms Dyn.read
#print axioms host
#print axioms batchPrice
#print axioms batchBudget
#print axioms budget
#print axioms totalTicks
#print axioms totalPrice
#print axioms pathTotal
#print axioms serviceBudget
#print axioms budget_eq
#print axioms decoder_le_path
#print axioms guest_le_pathTotal
#print axioms history_prices
#print axioms release
#print axioms history_support
#print axioms driver_support
#print axioms service_support
#print axioms serviceBudget_rate
#print axioms placed_history
#print axioms physical_totals
#print axioms Execution.row
#print axioms Iteration.store
#print axioms Boundary.failed_execution
#print axioms Boundary.rank_zero
#print axioms Boundary.losing_answer
#print axioms Boundary.nonmonotone

end CVPRelease.BatchCharge
