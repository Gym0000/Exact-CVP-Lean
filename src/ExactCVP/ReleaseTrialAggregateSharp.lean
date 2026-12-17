import ExactCVP.ReleaseTrialAggregatePath

/-!
# Estimates at the observed cardinalities

These estimates use the starting address, both bills and the public
offset. They can be applied before executing the first visit.
-/

namespace CVPRelease.TrialAggregate

open LinftySVP.Algorithm (Memory Program State)
open TurnTable (read Request)
open TrialFold (bill)
open CVP.Parameters (Schedule Cost)
open Finset (range)
open DenomRAM (addrLen)

def exactWidth (q : Policy) (n L a b N F : ℕ) :=
  CursorBound.W q.d (q.offset n L) (addrLen F)
    (addrLen (bill (q.alloc.fees n L) a b N))

def exactPrice (q : Policy) (n L a b N F : ℕ) :=
  bill (q.price.fees n L) a b N *
    factor (q.offset n L) q.e (exactWidth q n L a b N F)

variable {P : Program} {q : Policy} {n L X a Y b N f F : ℕ} {u : Memory}
  {p : ℕ → Port} {z : ℕ → State} {ticks room pay : ℕ → ℕ}
  {c : Schedule} {I : Cost}

theorem total_bill (tab : TurnTable.Result X a Y b N f u) (r : TrialFold.Fees) :
    total (read u) r = bill r a b N := by
  rw [total_eq,table_prices tab]

theorem sharp_le (tab : TurnTable.Result X a Y b N f u) (cap : Covered c n L (read u))
    (start : F.size ≤ I n L) :
    exactWidth q n L a b N F ≤ width c q I n L ∧
    exactPrice q n L a b N F ≤ price c q I n L := by
  have le (r : Tariff) : bill (r.fees n L) a b N ≤ envelope c r n L := by
    rw [← total_bill tab]
    exact cap r
  have bits : exactWidth q n L a b N F ≤ width c q I n L := by
    rw [exactWidth,addr_eq,addr_eq,width_eq,CursorBound.W_def,CursorBound.W_def]
    have space := Nat.size_le_size (le q.alloc)
    gcongr
  exact ⟨bits,Nat.mul_le_mul (le q.price) (factor_mono _ _ bits)⟩

/-- The actual maximum of fuel and elapsed time is charged at each
boundary. Only the numerical bill enters the word-width calculation. -/
theorem Trace.sharp (h : Trace P q n L (read u) p z ticks room pay)
    (tab : TurnTable.Result X a Y b N f u) :
    let F := frontier p z 0
    let B := exactWidth q n L a b N F
    ∀ i ≤ TurnTable.count a b N + 1,
      (frontier p z i).size ≤ B ∧
      frontier p z i ≤ F + (∑ j ∈ range i, room j) * factor (q.offset n L) q.d B ∧
      (∑ j ∈ range i, max (ticks j) ((z (j+1)).time - (z j).time)) ≤
        (∑ j ∈ range i, pay j) * factor (q.offset n L) q.e B ∧
      (∑ j ∈ range i, ticks j) ≤ exactPrice q n L a b N F ∧
      (z i).time ≤ (z 0).time + exactPrice q n L a b N F := by
  intro F B i hi
  have len : (read u).length = TurnTable.count a b N := by
    rw [tab.read_eq,TurnTable.requests_length]
  rw [← len] at hi
  have spatial := (sum_weights h.alloc).trans_eq (total_bill tab _)
  have temporal := (sum_weights h.time).trans_eq (total_bill tab _)
  let used := fun j => max (ticks j) ((z (j+1)).time - (z j).time)
  have bound := two_budgets (s := q.offset n L) (d := q.d) (e := q.e)
    (F := frontier p z) (charge := used) le_rfl spatial temporal
    (fun j hj => by rw [← allocation_eq]; exact (h.step j hj).grow)
    (fun j hj => by
      rw [← charge_eq]
      exact max_le (h.step j hj).ticks (Nat.sub_le_iff_le_add'.mpr (h.step j hj).time)) i hi
  have eq : CursorBound.W q.d (q.offset n L) (frontier p z 0).size
      (bill (q.alloc.fees n L) a b N).size = B := by
    simp only [B,F,exactWidth,addr_eq]
  rw [eq] at bound
  obtain ⟨addr,bits,spent,paid⟩ := bound
  exact ⟨bits,addr,spent,(Finset.sum_le_sum fun _ _ => le_max_left ..).trans paid,
    (h.physical i hi).2.trans_le (Nat.add_le_add_left
      ((Finset.sum_le_sum fun _ _ => le_max_right ..).trans paid) _)⟩

/-- A sharp stochastic execution bound. This produces a segment at the
smaller budget, including its resumption law at every larger fuel. -/
theorem Turns.sharp {α β σ : Type} {a₀ : σ} {s : State}
    {plan : PaidFold.Plan Request α σ β} {which : List Request → Port} {last : Port}
    (h : Turns q n L which last plan) (tab : TurnTable.Result X a Y b N f u)
    (input : plan.input (read u) a₀ s) :
    let F := cursor (which (read u)) s
    ∃ μ, Recorded plan.host q n L which last (read u) s (exactPrice q n L a b N F)
      (plan.reference (read u) a₀) plan.output μ := by
  intro F
  let K := bill (q.alloc.fees n L) a b N
  have safe : Safe q n L (exactWidth q n L a b N F) F (read u) := by
    rw [Safe,total_bill tab,exactWidth,addr_eq,addr_eq]
    exact CursorBound.key q.d (q.offset n L) F K _ _ (Nat.lt_size_self _) (Nat.lt_size_self _)
  obtain ⟨μ,stage⟩ := h.record input safe
  rw [total_bill tab] at stage
  exact ⟨μ,stage⟩

#print axioms exactWidth
#print axioms exactPrice
#print axioms total_bill
#print axioms sharp_le
#print axioms Trace.sharp
#print axioms Turns.sharp

end CVPRelease.TrialAggregate
