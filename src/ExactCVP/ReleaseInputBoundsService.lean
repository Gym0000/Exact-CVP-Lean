import ExactCVP.ReleaseInputBoundsCore

/-!
# All decoded service intervals in the original size parameters

The shared movement list costs one batch of draws. The larger estimate
also pays for a fresh batch at every warm repetition of every filtered
pair. The surrounding host operations have separate costs.
-/

namespace CVPRelease.InputBounds

open Spec (Basis)
open CVP.Parameters (Cost Schedule HasRate gamma labels cold hot)
open LinftySVP.Algorithm (Program)
open SvcRate (SmallBits)

variable {m n k L : ℕ} {B : Basis m n} {t : Fin m → ℚ} {s : CVPBase.LLLState m n}
  {S : Program} {U F P I : Cost} {ρ δ : ℝ} {c : Schedule}

/-- One shared net, plus allowance for regenerating it on every trial. -/
def drawLimit (A : Basis m n) (c : Schedule) : ℕ :=
  let pairs := (GridSolve.positions A (cold c n)).length * (GridSolve.positions A (hot c n)).length
  (1 + pairs * GridSolve.blockSize c n) *
    Moves.repetitions (Moves.height A (Moves.gridExponent A)) (hot c n) 4

theorem shared_le (A : Basis m n) (c : Schedule) :
    Moves.repetitions (Moves.height A (Moves.gridExponent A)) (hot c n) 4 ≤ drawLimit A c :=
  Nat.le_mul_of_pos_left _ (Nat.add_pos_left Nat.one_pos _)

/-- The exponential term is independent of the changes of coordinates. -/
def drawBudget (c : Schedule) : Cost := fun n L =>
  ((1 + 32 * W L) * W L) * Nat.pow 2 (132 * hot c n + labels c n)

theorem draw_product {pairs reps w a b : ℕ} (count : pairs ≤ w) (extra : reps ≤ w * 2^a) :
    (1 + pairs * (32 * 2^b)) * reps ≤ ((1 + 32 * w) * w) * 2^(a+b) := by
  have trial : 1 + pairs * (32 * 2^b) ≤ (1 + 32 * w) * 2 ^ b := by
    rw [add_mul, one_mul, ← Nat.mul_assoc, Nat.mul_comm 32 w]
    exact Nat.add_le_add (Nat.two_pow_pos _) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ count))
  refine (Nat.mul_le_mul trial extra).trans_eq ?_
  rw [pow_add, mul_mul_mul_comm, mul_comm (2^b)]

theorem BeforeTables.draws (h : BeforeTables B t s L k) (c : Schedule) :
    drawLimit s.basis c ≤ drawBudget c n L :=
  draw_product (b := labels c n) (h.grid.pairs (cold c n) (hot c n))
    (h.movement.repetitions (hot c n))

def serviceBudget (c : Schedule) (S : Program) (U F P I : Cost) : Cost :=
  fun n L => greedyPrice S U F P I n L + drawBudget c n L * price S U F P I n L

theorem serviceBudget_rate (fit : CVP.Parameters.Fits c ρ δ) (hr : 0 ≤ ρ)
    (hu : HasRate U ρ) (hf : SmallBits F) (hp : SmallBits P) (hi : SmallBits I) (S : Program) :
    HasRate (serviceBudget c S U F P I) (1 - gamma c) := by
  have poly := LinkRate.mul_zero_rate
    (CVP.Parameters.constant_one.add (LinkRate.scale_rate 32 W_rate)) W_rate
  have mov := (SvcRate.regeneration_rate fit poly (price_rate hr hu hf hp hi S)).raise
    (SvcRate.regeneration_margin fit).le
  have le : ρ ≤ 1 - gamma c := by linarith only [fit.preprocessing, fit.gamma_bounds.1]
  exact ((greedyPrice_rate hr hu hf hp hi S).raise le).add mov

/-- Each tape uses its own actual plan. Padding and rejected preparations
have zero decoder price. All three addresses can vary from draw to draw. -/
theorem BeforeTables.draw_prices (h : BeforeTables B t s L k) (c : Schedule)
    (S : Program) (U : Cost) {a : ℕ} (ha : a ≤ drawLimit s.basis c)
    (tapes : Fin a → NetTape.Tape n (Moves.height s.basis (Moves.gridExponent s.basis)))
    (f p pc : Fin a → ℕ) (hf : ∀ i, f i ≤ F n L) (hp : ∀ i, p i ≤ P n L)
    (hi : ∀ i, pc i ≤ I n L) :
    (∑ i, SvcRate.planPrice S U (f i) (p i) (pc i)
      (NetTape.prepare s.basis (Moves.height s.basis (Moves.gridExponent s.basis)) (tapes i))) ≤
      drawBudget c n L * price S U F P I n L := by
  calc
    _ ≤ ∑ _i : Fin a, price S U F P I n L := Finset.sum_le_sum fun i _ =>
      h.movement.plan_price S U (tapes i) (hf i) (hp i) (hi i)
    _ = a * price S U F P I n L := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (ha.trans (h.draws c))

/-- The greedy and movement prices can be charged together on a single
path, without any independence assumption on addresses or tapes. -/
theorem History.service_prices {x : Greedy.Tapes n} (path : History B S U x L)
    (orig : Input B t L) (c : Schedule)
    (f p pc : (i : Fin n) → Fin (x i).length → ℕ)
    (hf : ∀ i j, f i j ≤ F n L) (hp : ∀ i j, p i j ≤ P n L) (hi : ∀ i j, pc i j ≤ I n L)
    (a : ℕ) (ha : a ≤ drawLimit (Greedy.replay B x n).basis c)
    (tapes : Fin a → NetTape.Tape n (Moves.height (Greedy.replay B x n).basis
      (Moves.gridExponent (Greedy.replay B x n).basis)))
    (g q idx : Fin a → ℕ) (hg : ∀ i, g i ≤ F n L) (hq : ∀ i, q i ≤ P n L)
    (hj : ∀ i, idx i ≤ I n L) :
    let A := (Greedy.replay B x n).basis
    (∑ i : Fin n, ∑ j : Fin (x i).length,
      let l := (Spec.svpBits (Greedy.query B x i)).length
      Decode.price (f i j) (p i j) (pc i j) S.length l (U (n-i.val) l)) +
    (∑ i, SvcRate.planPrice S U (g i) (q i) (idx i)
      (NetTape.prepare A (Moves.height A (Moves.gridExponent A)) (tapes i))) ≤
    serviceBudget c S U F P I n L :=
  Nat.add_le_add (path.total_price f p pc hf hp hi)
    ((orig.beforeTables (path.states n)).draw_prices c S U ha tapes g q idx hg hq hj)

#print axioms drawLimit
#print axioms shared_le
#print axioms draw_product
#print axioms drawBudget
#print axioms serviceBudget
#print axioms BeforeTables.draws
#print axioms serviceBudget_rate
#print axioms BeforeTables.draw_prices
#print axioms History.service_prices

end CVPRelease.InputBounds
