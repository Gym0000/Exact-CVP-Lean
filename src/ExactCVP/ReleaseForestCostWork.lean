import ExactCVP.ReleaseForestCostSums

/-!
# Linear prices for the counted objects

Prices are arbitrary natural numbers, fixed over the run. The statement
is a way to use the counting theorem for different mathematical costs.
No correspondence with machine instructions is assumed. The structural
call price includes the terminal return, even if no forest is emitted.
-/

namespace CVPRelease.ForestCost

open CVP.Parameters

/-- Charges for one object of each kind in the inventory. -/
structure Prices where
  call : ℕ
  score : ℕ
  tree : ℕ
  record : ℕ
  digit : ℕ
  root : ℕ
  output : ℕ
  ticket : ℕ
  scalar : ℕ
  bit : ℕ

namespace Prices

variable (P : Prices)

/-- One score per captured suffix row and one charge per actual root
before selection. Each record owns just its own route and sampler. -/
def level (n : ℕ) (s : Slot) :=
  s.captured * P.score + s.repetitions * P.tree + s.records * P.record +
  s.digits * P.digit + s.raw * P.root + s.kept * P.output +
  s.tickets n * P.ticket + s.reverseSlots * P.scalar + s.fresh * P.bit

def work (n : ℕ) (ss : List Slot) :=
  (ss.length + 1) * P.call + total (P.level n) ss

/-- Only single-record quantities appear in this factor. -/
def unit (n b H : ℕ) :=
  P.score + P.tree + P.record + Regime.height n * P.digit + P.root + P.output +
  (Nat.pow n 3 + 2) * P.ticket + n * P.scalar + unitBits n b H * P.bit

theorem work_nil (n : ℕ) : P.work n [] = P.call := by
  change 1 * P.call + 0 = _
  rw [Nat.one_mul, Nat.add_zero]

/-- A single copy of the preceding work, independent of repetitions. -/
theorem work_cons (n : ℕ) (s : Slot) (ss : List Slot) :
    P.work n (s :: ss) = P.work n ss + P.call + P.level n s := by
  rw [work, work, List.length_cons, total_cons, Nat.succ_mul (ss.length+1)]
  omega

theorem level_le {n b H : ℕ} {s : Slot} (h : s.Valid n b H) :
    P.level n s ≤ s.records * P.unit n b H := by
  have hc : s.captured ≤ s.records := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    h.twice_capture
  have hk := h.retained.trans h.raw_le
  have hd : s.digits ≤ s.records * Regime.height n := by
    rw [Regime.height_eq]
    exact h.digits_le
  unfold level unit
  simp only [Nat.mul_add s.records, ← Nat.mul_assoc s.records]
  rw [← Nat.mul_add s.records (Nat.pow n 3) 2]
  repeat' apply Nat.add_le_add
  · exact Nat.mul_le_mul_right _ hc
  · exact Nat.mul_le_mul_right _ h.trees_le
  · exact le_rfl
  · exact Nat.mul_le_mul_right _ hd
  · exact Nat.mul_le_mul_right _ h.raw_le
  · exact Nat.mul_le_mul_right _ hk
  · exact Nat.mul_le_mul_right _ (s.ticket_slots n)
  · exact Nat.mul_le_mul_right _ h.reverse_slots
  · exact Nat.mul_le_mul_right _ h.fresh_le

theorem work_le {n b H r L : ℕ} {ss : List Slot} (h : Inventory n b H r L ss) :
    P.work n ss ≤ (r+1) * P.call + recordBudget n b r * P.unit n b H :=
  Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right h.emits _))
    ((total_factor (f := P.level n) (g := Slot.records) (c := P.unit n b H)
      (fun s hs => P.level_le (h.levels s hs).1)).trans
      (Nat.mul_le_mul_right _ h.record_budget))

theorem work_at_rank {n b H r L t : ℕ} {ss : List Slot}
    (h : Inventory n b H r L ss) (hr : r ≤ t) :
    P.work n ss ≤ (t+1) * P.call +
      32 * 2 ^ (t + 5 * padding n) * (t + padding n + b + 1) * P.unit n b H :=
  (P.work_le h).trans (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right hr _))
    (Nat.mul_le_mul_right _ ((recordBudget_mono n b hr).trans (recordBudget_le ..))))

end Prices

#print axioms Prices.level
#print axioms Prices.work
#print axioms Prices.unit
#print axioms Prices.work_cons
#print axioms Prices.level_le
#print axioms Prices.work_le
#print axioms Prices.work_at_rank
#print axioms Prices
#print axioms Prices.work_nil

end CVPRelease.ForestCost
