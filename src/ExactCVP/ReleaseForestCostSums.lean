import ExactCVP.ReleaseForestCostLedger

/-!
# Additive inventory of the full history

The unit of accounting is a generated record. A repetition starts one
tree. Each slot captures a table once for scoring, and the tape allocates
one payload and one route per record. These are mathematical counts.
In particular they assign no implementation cost to searching an array,
selecting distinct rows or implementing a dictionary.
-/

namespace CVPRelease.ForestCost

open CVP CVP.Parameters

/-- Closed geometric budget, zero for a terminal projection. -/
def recordBudget (n b r : ℕ) := 2 * rows n b r - 2 * rows n b 0

/-- Sufficient length of a single flat tape for every possible history. -/
def tapeBudget (n b H r : ℕ) := recordBudget n b r * unitBits n b H

/-- One depth count per fresh tree, including the root generation. -/
def Slot.generations (s : Slot) := s.repetitions * s.depth

/-- The combinatorial slot inventory of TreeInventory, over all the
trees of this emit. This is a capacity, independent of occupancy. -/
def Slot.capacity (n : ℕ) (s : Slot) :=
  s.repetitions * Nat.pow 2 (route s.depth + (s.rank + Regime.pad n))

variable {n b r t L H : ℕ} {ss : List Slot} {s : Slot}

theorem recordBudget_mono (n b : ℕ) (h : r ≤ t) :
    recordBudget n b r ≤ recordBudget n b t :=
  Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (rows_mono n b h)) _

theorem tapeBudget_mono (n b H : ℕ) (h : r ≤ t) :
    tapeBudget n b H r ≤ tapeBudget n b H t :=
  Nat.mul_le_mul_right _ (recordBudget_mono n b h)

theorem recordBudget_le (n b r : ℕ) :
    recordBudget n b r ≤ 32 * 2 ^ (r + 5 * padding n) * (r + padding n + b + 1) := by
  apply (Nat.sub_le ..).trans_eq
  rw [rows_eq]
  ring

theorem tapeBudget_le (n b H r : ℕ) :
    tapeBudget n b H r ≤
      32 * 2 ^ (r + 5 * padding n) * (r + padding n + b + 1) * unitBits n b H :=
  Nat.mul_le_mul_right _ (recordBudget_le ..)

/-- Counter widths are small even when the number of records is large. -/
theorem recordBudget_size (n b r : ℕ) : (recordBudget n b r).size ≤ indexCap n b r + 1 := by
  apply (Nat.size_le_size (Nat.sub_le ..)).trans
  rw [two_mul]
  have he := Nat.size_le.mpr (rows_lt n b r)
  exact ScalarBounds.size_add he he

theorem tapeBudget_size (n b H r : ℕ) :
    (tapeBudget n b H r).size ≤ indexCap n b r + 1 + (unitBits n b H).size :=
  ScalarBounds.size_mul (recordBudget_size ..) le_rfl

namespace Slot

theorem capacity_eq (s : Slot) (n : ℕ) :
    s.capacity n = s.repetitions * slots n s.rank 0 s.depth := by
  rw [capacity, slot_count, Nat.sub_zero, Regime.pad_eq, route, Nat.mul_comm s.depth]
  rfl

theorem ticket_slots (s : Slot) (n : ℕ) : s.tickets n ≤ s.records * (n^3 + 2) := by
  unfold tickets
  split
  · exact le_rfl
  · exact Nat.zero_le _

namespace Valid

variable (h : s.Valid n b H)
include h

theorem records_eq : s.records = s.repetitions * treeCap n s.rank := by
  rw [h.count, rows, repetitions, h.shape.trees]

theorem trees_le : s.repetitions ≤ s.records := by
  rw [h.records_eq]
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem generations_le : s.generations ≤ s.digits := by
  rw [Slot.generations, h.digits_eq]
  exact Nat.mul_le_mul_right _ h.trees_le

theorem twice_capture : 2 * s.captured ≤ s.records := by
  have hd : s.out < s.rank := Nat.sub_lt (h.removed.trans_le h.cut_le) h.removed
  rw [h.count]
  exact (Nat.mul_le_mul_left _ h.suffix).trans (rows_double n b hd)

theorem capacity_le {c : Schedule} (ok : Regime.Valid c n) : s.capacity n ≤ s.records := by
  rw [h.records_eq, capacity, treeCap]
  have hd := route_mono (h.generations.trans_eq (Regime.height_eq n).symm)
  have hw := route_le_pad ok
  rw [Regime.pad_eq]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem reverse_slots : s.reverseSlots ≤ s.records * n := by
  unfold reverseSlots
  split
  · exact Nat.mul_le_mul_left _ (h.cut_le.trans h.rank_le)
  · exact Nat.zero_le _

theorem emitted_bits : s.raw.size ≤ indexCap n b s.rank ∧ s.kept.size ≤ indexCap n b s.rank := by
  have hi := Nat.size_le.mpr (rows_lt n b s.rank)
  exact ⟨(Nat.size_le_size (h.raw_le.trans_eq h.count)).trans hi,
    (Nat.size_le_size h.kept_le).trans hi⟩

theorem request_size :
    s.fresh.size ≤ indexCap n b s.rank + (unitBits n b H).size := by
  apply (Nat.size_le_size h.fresh_le).trans
  rw [h.count]
  exact ScalarBounds.size_mul (Nat.size_le.mpr (rows_lt ..)) le_rfl

end Valid
end Slot

/-- The same occurrence counts over the complete history. The only
multipliers of the record count are small per-record quantities. -/
structure Inventory (n b H r L : ℕ) (ss : List Slot) : Prop where
  emits : ss.length ≤ r
  cuts : total Slot.cut ss = r
  levels : ∀ s ∈ ss, s.Valid n b H ∧ s.rank ≤ r
  descending : ss.Pairwise (fun s t => t.rank < s.rank)
  lengths : L :: ss.map Slot.captured = ss.map Slot.kept ++ [1]
  rank_list : r :: ss.map Slot.out = ss.map Slot.rank ++ [0]
  captured : L + total Slot.captured ss = total Slot.kept ss + 1
  scores : 2 * total Slot.captured ss ≤ total Slot.records ss
  trees : total Slot.repetitions ss ≤ total Slot.records ss
  tree_bound : total Slot.repetitions ss ≤ r * Cover.repetitions r (Regime.pad n) b
  depth : total Slot.depth ss ≤ r * maxDepth n
  generations : total Slot.generations ss ≤ total Slot.digits ss
  routes : total Slot.digits ss ≤ total Slot.records ss * maxDepth n
  inspected : total Slot.inspected ss ≤ total Slot.records ss
  raw : total Slot.raw ss ≤ total Slot.records ss
  retained : total Slot.kept ss ≤ total Slot.raw ss
  records : total Slot.records ss = total (rows n b) (ss.map Slot.rank)
  slots : ∀ {c : Schedule}, Regime.Valid c n → total (Slot.capacity n) ss ≤ total Slot.records ss
  tickets : total (fun s => s.tickets n) ss ≤ total Slot.records ss * (n^3+2)
  reverseSlots : total Slot.reverseSlots ss ≤ total Slot.records ss * n
  bits : total Slot.fresh ss =
    total (fun s => s.tickets n * s.ticketBits) ss +
    total (fun s => s.reverseSlots * ScalarBounds.tapeBound s.scalar (n^3)) ss +
    total Slot.routing ss
  bit_bound : total Slot.fresh ss ≤ total Slot.records ss * unitBits n b H
  record_budget : total Slot.records ss ≤ recordBudget n b r
  tape_budget : total Slot.fresh ss ≤ tapeBudget n b H r

theorem Ledger.record_budget {e a : ℕ} (h : Ledger n b H e a r L ss) :
    total Slot.records ss ≤ recordBudget n b r := by
  have ge := h.geometric
  have low := rows_mono n b (Nat.zero_le e)
  unfold recordBudget
  omega

theorem Ledger.tape_budget {e a : ℕ} (h : Ledger n b H e a r L ss) :
    total Slot.fresh ss ≤ tapeBudget n b H r :=
  h.fresh_le.trans (Nat.mul_le_mul_right _ h.record_budget)

theorem Ledger.inventory (h : Ledger n b H 0 1 r L ss) : Inventory n b H r L ss := by
  refine ⟨h.count, h.cuts, fun s hs => ⟨h.each s hs, h.rank_le s hs⟩, h.descending,
    h.lengths, h.ranks, h.capture_sum, ?_, total_le (fun s hs => (h.each s hs).trees_le),
    ?_, ?_, total_le (fun s hs => (h.each s hs).generations_le),
    total_factor (fun s hs => (h.each s hs).digits_le),
    total_le (fun s hs => (h.each s hs).inspected_le),
    total_le (fun s hs => (h.each s hs).raw_le),
    total_le (fun s hs => (h.each s hs).retained), h.records_eq,
    fun ok => total_le (fun s hs => (h.each s hs).capacity_le ok),
    total_factor (fun s _ => s.ticket_slots n),
    total_factor (fun s hs => (h.each s hs).reverse_slots),
    h.fresh_sum, h.fresh_le, h.record_budget, h.tape_budget⟩
  · rw [Nat.mul_comm, ← total_mul]
    exact total_le fun s hs => (Nat.mul_comm s.captured 2).trans_le (h.each s hs).twice_capture
  · refine (total_bound ?_).trans (Nat.mul_le_mul_right _ h.count)
    intro s hs
    rw [Slot.repetitions, (h.each s hs).shape.trees, Cover.repetitions_eq, Cover.repetitions_eq]
    have := h.rank_le s hs
    exact Nat.mul_le_mul_left _ (by omega)
  · exact (total_bound fun s hs => (h.each s hs).generations).trans
      (Nat.mul_le_mul_right _ h.count)

#print axioms recordBudget
#print axioms tapeBudget
#print axioms Slot.generations
#print axioms Slot.capacity
#print axioms Slot.capacity_eq
#print axioms recordBudget_size
#print axioms tapeBudget_size
#print axioms Slot.Valid.capacity_le
#print axioms Ledger.inventory
#print axioms Inventory
#print axioms recordBudget_mono
#print axioms tapeBudget_mono
#print axioms recordBudget_le
#print axioms tapeBudget_le
#print axioms Slot.ticket_slots
#print axioms Slot.Valid.records_eq
#print axioms Slot.Valid.trees_le
#print axioms Slot.Valid.generations_le
#print axioms Slot.Valid.twice_capture
#print axioms Slot.Valid.reverse_slots
#print axioms Slot.Valid.emitted_bits
#print axioms Slot.Valid.request_size
#print axioms Ledger.record_budget
#print axioms Ledger.tape_budget

end CVPRelease.ForestCost
