import ExactCVP.ReleaseSvcRateGrid

/-!
# Sums of actual prices over varying tapes and placements

A batch records a possible list of attempts. Its size bound covers every
ordered grid pair, every amplification round, all warm trials, and a new
hot net per trial. No probabilistic independence is needed for the bound.
-/

namespace CVPRelease.SvcRate

open CVP.Parameters
open LinftySVP.Algorithm (Program State)
open Spec (Basis cvpBits svpBits)

/-- Numerical bounds for the caller. The host field covers work outside the
decoded interval on each attempted draw, including skipped calls. -/
structure Limits where
  bank : Cost
  src : Cost
  pc : Cost
  rounds : Cost
  confidence : Cost
  host : Cost

/-- These are hypotheses about size and resource bounds, independent of any code. -/
structure Limits.Rates (b : Limits) : Prop where
  bank : SmallBits b.bank
  src : SmallBits b.src
  pc : SmallBits b.pc
  rounds : HasRate b.rounds 0
  confidence : HasRate b.confidence 0
  host : HasRate b.host 0

/-- All ordered pairs, including both orientations and the diagonal. -/
def Limits.pairs (b : Limits) : Cost := fun n L => gridSize n L ^ 2 * b.rounds n L

/-- The argument of the finite maximum over lengths. -/
def gridParameter (n L : ℕ) := L + tapeHeight n L

theorem gridParameter_rate : HasRate gridParameter 0 :=
  LinkRate.length_rate.add tapeHeight_rate

/-- The count uses the grid and height computed from the actual matrix. -/
def attempts {m n : ℕ} (A : Basis m n) (c : CVP.Parameters.Schedule) (rounds k : ℕ) : ℕ :=
  (Grid.squares (Grid.matrixGrid A)).length ^ 2 * rounds * 2 ^ labels c n *
    Moves.repetitions (Moves.height A (Moves.gridExponent A)) (hot c n) k

/-- Each entry is a possible draw at the public grid radius. The choices of
addresses, local cost and tape can depend on all earlier outcomes. -/
structure Batch (c : CVP.Parameters.Schedule) (b : Limits) (n L : ℕ) where
  rows : ℕ
  A : Basis rows n
  target : Fin rows → ℚ
  full : LinearIndependent ℚ A.col
  length : (cvpBits A target).length = L
  count : ℕ
  count_le : count ≤ attempts A c (b.rounds n L) (b.confidence n L)
  tape : Fin count → NetTape.Tape n (Moves.height A (Moves.gridExponent A))
  bank : Fin count → ℕ
  src : Fin count → ℕ
  pc : Fin count → ℕ
  extra : Fin count → ℕ
  bank_le : ∀ i, bank i ≤ b.bank n L
  src_le : ∀ i, src i ≤ b.src n L
  pc_le : ∀ i, pc i ≤ b.pc n L
  extra_le : ∀ i, extra i ≤ b.host n L

variable {c : CVP.Parameters.Schedule} {b : Limits} {n L : ℕ} {ρ δ : ℝ}
    {S : Program} {T : Cost}

namespace Batch

variable (z : Batch c b n L)

theorem parameter_le :
    (svpBits z.A).length + Moves.height z.A (Moves.gridExponent z.A) ≤ gridParameter n L := by
  have h := Nat.add_le_add (basis_length_le z.A z.target) (tapeHeight_le z.A z.target)
  rw [z.length] at h
  exact h

theorem count_bound : z.count ≤ draws c b.pairs tapeHeight b.confidence n L := by
  have grid := gridSize_le z.A z.target
  have height := tapeHeight_le z.A z.target
  rw [z.length] at grid height
  refine z.count_le.trans (Nat.mul_le_mul ?_ (repetitions_le height le_rfl))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left grid 2))

/-- The exact price for the selected query or zero for a skipped call. -/
def interval (S : Program) (T : Cost) (i : Fin z.count) : ℕ :=
  planPrice S T (z.bank i) (z.src i) (z.pc i)
    (NetTape.prepare z.A (Moves.height z.A (Moves.gridExponent z.A)) (z.tape i))

/-- The guest budget is evaluated separately at every transmitted length. -/
noncomputable def total (S : Program) (T : Cost) : ℕ :=
  ∑ i, (z.interval S T i + z.extra i)

theorem interval_le (S : Program) (T : Cost) (i : Fin z.count) :
    z.interval S T i ≤ queryPrice S T b.bank b.src b.pc gridParameter n L :=
  planPrice_le S T z.full (z.tape i) z.parameter_le (z.bank_le i) (z.src_le i) (z.pc_le i)

/-- At an issued entry the summand itself pays for resumption, elapsed time
and twice that amount of peak growth, including failed calls. -/
theorem served (hs : Spec.ExactSVP S ρ) (i : Fin z.count)
    {q : NetTape.Call z.rows n}
    (ask : NetTape.prepare z.A (Moves.height z.A (Moves.gridExponent z.A)) (z.tape i) = .ask q)
    {H : Program} {s : State} {out d : ℕ} (base : s.pc = z.pc i)
    (pl : Guest.Placed H s.pc (Decode.code s.pc S))
    (st : Decode.Start (z.bank i) (z.src i) out d n s (svpBits q.query)) :
    ∃ μ, Served H S (z.bank i) (z.src i) out d s q (Rect.cost hs)
      (Rect.queryCap (Rect.cost hs) n (gridParameter n L)) (z.interval S (Rect.cost hs) i) μ := by
  obtain ⟨μ, r⟩ := issued hs z.full ask z.parameter_le (z.bank_le i) (z.src_le i)
    (base.le.trans (z.pc_le i)) pl st
  refine ⟨μ, r.execution, r.law, r.success, ?_, r.guest⟩
  rw [interval, ask, base]
  exact le_rfl

end Batch

/-- A single envelope at the original rank and CVP bit length. -/
noncomputable def gridBudget (c : CVP.Parameters.Schedule) (b : Limits) (S : Program)
    (T : Cost) : Cost :=
  hotCost c b.pairs tapeHeight b.confidence (queryPrice S T b.bank b.src b.pc gridParameter) b.host

theorem Batch.total_le (z : Batch c b n L) (S : Program) (T : Cost) :
    z.total S T ≤ gridBudget c b S T n L := by
  let q := queryPrice S T b.bank b.src b.pc gridParameter n L
  calc
    _ ≤ ∑ _i : Fin z.count, (q + b.host n L) := Finset.sum_le_sum fun i _ =>
      Nat.add_le_add (z.interval_le S T i) (z.extra_le i)
    _ = z.count * (q + b.host n L) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ z.count_bound

theorem gridBudget_rate (fit : Fits c ρ δ) (hr : 0 ≤ ρ) (hb : b.Rates)
    (ht : HasRate T ρ) (S : Program) :
    HasRate (gridBudget c b S T) (1 - gamma c) :=
  hot_query_rate fit hr (LinkRate.mul_zero_rate (pow_rate gridSize_rate 2) hb.rounds)
    tapeHeight_rate hb.confidence hb.host hb.bank hb.src hb.pc LinkRate.length_rate ht S

/-- The supremum is taken over sums of actual selected prices, including
all legal inputs of the specified size. Empty size classes cost zero. -/
noncomputable def worstTotal (c : CVP.Parameters.Schedule) (b : Limits) (S : Program)
    (T : Cost) : Cost :=
  fun n L => ⨆ z : Batch c b n L, z.total S T

theorem Batch.le_worst (z : Batch c b n L) (S : Program) (T : Cost) :
    z.total S T ≤ worstTotal c b S T n L := by
  have bound : BddAbove (Set.range fun v : Batch c b n L => v.total S T) := by
    refine ⟨gridBudget c b S T n L, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact v.total_le S T
  exact le_ciSup bound z

theorem worstTotal_rate (fit : Fits c ρ δ) (hr : 0 ≤ ρ) (hb : b.Rates)
    (ht : HasRate T ρ) (S : Program) :
    HasRate (worstTotal c b S T) (1 - gamma c) :=
  (gridBudget_rate fit hr hb ht S).mono fun _ _ => ciSup_le' fun z => z.total_le S T

#print axioms Batch.served
#print axioms Batch.total_le
#print axioms Batch.le_worst
#print axioms gridBudget_rate
#print axioms worstTotal_rate

end CVPRelease.SvcRate
