import ExactCVP.ReleaseTrialAggregatePath

/-! # Empty schedules, repeated triples and independent exponential allowances -/
namespace CVPRelease.TrialAggregate.Boundary

open CVP.Parameters (Schedule Cost Fits HasRate alpha cold expTwo expTwo_le expTwo_nat
  expTwo_sub expTwo_add)
open LinftySVP.Algorithm (Memory)
open TrialFold (Fees bill fee)
open TurnTable (requests)
open LinkRate (rank_rate length_rate const_rate)
open Finset (range)

variable {u : Memory} {X Y a b N f : ℕ} {c : Schedule} {ρ δ : ℝ}

theorem empty_cold (h : TurnTable.Result X 0 Y b N f u) (w : Fees) :
    TurnTable.read u = [TurnTable.fallback] ∧
    ∑ i ∈ range ((u 151).toNat+1), slot u w i = w.fallback + w.done := by
  rw [h.read_eq,TurnTable.no_cold,slot_total h]
  simp [bill]

theorem empty_hot (h : TurnTable.Result X a Y 0 N f u) (w : Fees) :
    TurnTable.read u = (List.range a).map (TurnTable.direct X) ++ [TurnTable.fallback] ∧
    ∑ i ∈ range ((u 151).toNat+1), slot u w i = a*w.direct + w.fallback + w.done := by
  rw [h.read_eq,TurnTable.no_hot,slot_total h]
  simp [bill]

theorem zero_repetitions (h : TurnTable.Result X a Y b 0 f u) (w : Fees) :
    TurnTable.read u = (List.range a).map (TurnTable.direct X) ++ [TurnTable.fallback] ∧
    TurnTable.ticks a b 0 = 24+15*a ∧
    ∑ i ∈ range ((u 151).toNat+1), slot u w i = a*w.direct + w.fallback + w.done := by
  rw [h.read_eq,(TurnTable.no_copies X a Y b).1,(TurnTable.no_copies X a Y b).2,slot_total h]
  simp [bill]

/-- Aliased bases, two directs, one fallback, twelve hot calls, one exit. -/
theorem multiplicity :
    let w : Fees := ⟨37,5,11,13⟩
    let rs := requests 258 2 258 2 3
    rs.map (fee w) = [37,37,11] ++ List.replicate 12 5 ∧ total rs w = 158 := by
  decide

/-- An empty finite recurrence uses no weight. -/
theorem zero_steps (d e s F : ℕ) :
    let w := fun _ : ℕ => 0
    F.size ≤ CursorBound.W d s F.size 0 ∧
    ∑ i ∈ range 0, w i * factor s e F.size = 0 := by
  intro w
  have bound := two_budgets (N := 0) (d := d) (e := e) (s := s) (a := F.size)
    (F := fun _ => F) (w := w) (v := w) (K := 0) (M := 0) (charge := w)
    le_rfl (by simp) (by simp) (by simp) (by simp) 0 le_rfl
  exact ⟨bound.2.1,Finset.sum_range_zero _⟩

def exponential (k : ℕ) : Cost := fun n _ => Nat.pow 2 (k*n)

theorem exponential_rate (k : ℕ) : HasRate (exponential k) k := by
  refine ⟨0,fun η hη => ⟨1,one_pos,fun n _ => ?_⟩⟩
  change ((2^(k*n) : ℕ) : ℝ) ≤ _
  rw [pow_zero,mul_one,Nat.cast_one,one_mul,Nat.cast_pow,Nat.cast_ofNat,← expTwo_nat]
  apply expTwo_le
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hη.le) (Nat.cast_nonneg _)

/-- Every class varies. The direct time uses the exact cold saving
and the hot time uses the meter quota. Both allocation exponents can
be chosen arbitrarily far above one. -/
def examplePolicy (c : Schedule) (k : ℕ) : Policy where
  alloc := ⟨exponential k, exponential (k+1), fun _ L => L+1, exponential (k+2)⟩
  price := ⟨fun n _ => Nat.pow 2 (n-cold c n), fun n _ => Meter.limit c n,
    fun _ L => L+1, fun n L => n+L+1⟩
  offset := fun n L => n+L
  d := 7
  e := 3

theorem example_valid (fit : Fits c ρ δ) (k : ℕ) : Valid c (examplePolicy c k) := by
  have small := length_rate.add (const_rate 1)
  have both := rank_rate.add length_rate
  refine ⟨⟨_,_,_,_,exponential_rate k,exponential_rate (k+1),small,exponential_rate (k+2)⟩,
    ⟨?_,JoinEnvelope.limit_rate fit,small,both.add (const_rate 1)⟩,both⟩
  refine ⟨0,fun η hη => ⟨2,by decide,fun n _ => ?_⟩⟩
  change ((2^(n-cold c n) : ℕ) : ℝ) ≤ _
  rw [pow_zero,mul_one,Nat.cast_pow,Nat.cast_ofNat,← expTwo_sub (fit.integer n).cold_le]
  have le := expTwo_le (show (n : ℝ) - cold c n ≤ 1 + (1 - alpha c + η)*n by
    linarith only [(fit.floor_cold n).2,mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) n)])
  rwa [expTwo_add,show expTwo 1 = 2 by simp [expTwo]] at le

theorem separation (fit : Fits c ρ δ) (k pc : ℕ) :
    HasRate (width c (examplePolicy c k) (initial c)) 0 ∧
    HasRate (combined c (examplePolicy c k) pc) (1-alpha c) ∧
    ∃ r, HasRate (growth c (examplePolicy c k) (initial c)) r :=
  ⟨(example_valid fit k).width_rate fit (initial_rate fit),
    combined_rate fit (example_valid fit k) pc,
    (example_valid fit k).growth_rate fit (initial_rate fit)⟩

#print axioms empty_cold
#print axioms empty_hot
#print axioms zero_repetitions
#print axioms multiplicity
#print axioms zero_steps
#print axioms examplePolicy
#print axioms exponential
#print axioms example_valid
#print axioms exponential_rate
#print axioms separation

end CVPRelease.TrialAggregate.Boundary
