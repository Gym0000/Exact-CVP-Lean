import ExactCVP.ReleaseMovePriceGrowth

/-! # Total draw and reset costs on a changing sequence of bases -/

namespace CVPRelease.MovePrice

open Spec (Basis)
open MatVec (Mat)
open LinftySVP.Algorithm (Program)
open CVP.Parameters (Cost HasRate Schedule Fits hot gamma alpha)

variable {m n h u L k : ℕ} {B : Basis m n} {M : Mat m n} {e : ℤ}
  {F U : Cost} {c : Schedule} {ρ δ : ℝ}

/-- The budget when F already bounds both addresses at each draw. -/
noncomputable def totalBudget (c : Schedule) (S : Program) (U F : Cost) (pc resetPC : ℕ) : Cost :=
  fun n L => countBudget c n L * budget S U F pc resetPC n L

theorem totalBudget_sharp (fit : Fits c ρ δ) (hu : HasRate U ρ) (hf : HasRate F 0)
    (S : Program) (pc resetPC : ℕ) :
    HasRate (totalBudget c S U F pc resetPC) (132 * gamma c + max 0 ρ) :=
  (countBudget_rate fit).mul (budget_rate hu hf S pc resetPC)

/-- The lower bound on the schedule divisor also covers negative guest rates. -/
theorem margin (fit : Fits c ρ δ) : 132 * gamma c + max 0 ρ < 1 - gamma c := by
  rcases le_total 0 ρ with h | h
  · rw [max_eq_right h]
    linarith only [fit.preprocessing, fit.gamma_bounds.1]
  · rw [max_eq_left h]
    linarith only [fit.gamma_bounds.2]

theorem totalBudget_rate (fit : Fits c ρ δ) (hu : HasRate U ρ) (hf : HasRate F 0)
    (S : Program) (pc resetPC : ℕ) :
    HasRate (totalBudget c S U F pc resetPC) (1 - alpha c) := by
  have le : 1 - gamma c ≤ 1 - alpha c :=
    sub_le_sub_left (fit.margins.order.1.trans fit.margins.order.2).le _
  exact (totalBudget_sharp fit hu hf S pc resetPC).raise ((margin fit).le.trans le)

/-- The actual repetition count can multiply the uniform price before
being enlarged to the public count bound. -/
theorem Bounds.product_le (b : Bounds B M e h u L) (c : Schedule)
    (S : Program) (U F : Cost) (pc resetPC : ℕ) :
    Moves.repetitions h (hot c n) 4 * budget S U F pc resetPC n L ≤
      totalBudget c S U F pc resetPC n L :=
  Nat.mul_le_mul_right _ (b.count_le c)

/-- Both addresses may depend on the whole history. A reset is charged
even on the final draw. No addresses beyond the prefix are inspected. -/
theorem Bounds.sum_le (b : Bounds B M e h u L)
    (P o : ℕ → ℕ) (hp : ∀ i < k, (P i).size ≤ F n L) (ho : ∀ i < k, (o i).size ≤ F n L)
    (S : Program) (U : Cost) (pc resetPC : ℕ) :
    (∑ i ∈ Finset.range k, (MoveOne.cost S U B M e (P i) h pc (o i) u +
      MoveOne.resetCost (P i) h u e B resetPC)) ≤ k * budget S U F pc resetPC n L := by
  calc
    _ ≤ ∑ _i ∈ Finset.range k, budget S U F pc resetPC n L :=
      Finset.sum_le_sum fun i hi => b.one_le (hp i (Finset.mem_range.mp hi))
        (ho i (Finset.mem_range.mp hi)) S U pc resetPC
    _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem Bounds.total_le (b : Bounds B M e h u L) (hk : k ≤ Moves.repetitions h (hot c n) 4)
    (P o : ℕ → ℕ) (hp : ∀ i < k, (P i).size ≤ F n L) (ho : ∀ i < k, (o i).size ≤ F n L)
    (S : Program) (U : Cost) (pc resetPC : ℕ) :
    (∑ i ∈ Finset.range k, (MoveOne.cost S U B M e (P i) h pc (o i) u +
      MoveOne.resetCost (P i) h u e B resetPC)) ≤ totalBudget c S U F pc resetPC n L :=
  (b.sum_le P o hp ho S U pc resetPC).trans (Nat.mul_le_mul_right _ (hk.trans (b.count_le c)))

/-- F need only bound the two initial widths for a fixed output and an
advancing allocation cursor. -/
noncomputable def growingBudget (c : Schedule) (S : Program) (U F : Cost)
    (pc resetPC : ℕ) : Cost :=
  totalBudget c S U (grownBits c F) pc resetPC

theorem growingBudget_rate (fit : Fits c ρ δ) (hu : HasRate U ρ) (hf : HasRate F 0)
    (S : Program) (pc resetPC : ℕ) :
    HasRate (growingBudget c S U F pc resetPC) (1 - alpha c) :=
  totalBudget_rate fit hu (grownBits_rate fit hf) S pc resetPC

theorem Bounds.growing_total (b : Bounds B M e h u L)
    (hk : k ≤ Moves.repetitions h (hot c n) 4) (P : ℕ → ℕ) (o : ℕ)
    (hp : (P 0).size ≤ F n L) (ho : o.size ≤ F n L)
    (step : ∀ i < k, P (i+1) ≤ MoveOne.limit (P i) h B)
    (S : Program) (U : Cost) (pc resetPC : ℕ) :
    (∑ i ∈ Finset.range k, (MoveOne.cost S U B M e (P i) h pc o u +
      MoveOne.resetCost (P i) h u e B resetPC)) ≤ growingBudget c S U F pc resetPC n L :=
  b.total_le hk P (fun _ => o) (fun _ hi => (b.growth P hp step hk hi.le).2)
    (fun _ _ => ho.trans (le_grownBits ..)) S U pc resetPC

/-- Both addresses can instead range over the same enlarged interval,
without any step relation or monotonicity requirement on the sequence. -/
theorem Bounds.scaled_total (b : Bounds B M e h u L) (c : Schedule) (a d start : ℕ)
    (hs : start.size ≤ F n L) (P o : ℕ → ℕ) (S : Program) (U : Cost) (pc resetPC : ℕ) :
    let k := Moves.repetitions h (hot c n) 4
    let endAddr := a * (start + k * MoveOne.increment h B) + d
    (∀ i < k, P i ≤ endAddr) → (∀ i < k, o i ≤ endAddr) →
    (∑ i ∈ Finset.range k, (MoveOne.cost S U B M e (P i) h pc (o i) u +
      MoveOne.resetCost (P i) h u e B resetPC)) ≤
        totalBudget c S U (scaledBits (grownBits c F) a d) pc resetPC n L := by
  intro k endAddr hp ho
  exact b.total_le (c := c) le_rfl P o (fun i hi => b.scaled_frontier_size hs (hp i hi))
    (fun i hi => b.scaled_frontier_size hs (ho i hi)) S U pc resetPC

#print axioms totalBudget_sharp
#print axioms margin
#print axioms totalBudget_rate
#print axioms Bounds.product_le
#print axioms Bounds.sum_le
#print axioms Bounds.total_le
#print axioms growingBudget_rate
#print axioms Bounds.growing_total
#print axioms Bounds.scaled_total

end CVPRelease.MovePrice
