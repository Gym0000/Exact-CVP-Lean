import ExactCVP.ReleaseForestCostCall
import ExactCVP.ReleaseForestCostTrees

/-!
# One captured child and one adaptive call to SupplyBits

A slot describes a single emit. The saved lengths and tape reservation
are observations of its actual input and output. The list of counts keeps
the repetition boundaries, even for trees that contribute no roots.
-/

namespace CVPRelease.ForestCost

open CVP CVP.Parameters CVP.IntegerAveraging

structure Slot where
  rank : ℕ
  cut : ℕ
  inner : ℕ
  captured : ℕ
  scalar : ℕ
  ticketBits : ℕ
  payload : ℕ
  trees : List TreeCount
  kept : ℕ
  fresh : ℕ

namespace Slot

variable (s : Slot)

def out := s.rank - s.cut
def depth := s.inner + 1
def repetitions := s.trees.length
def records := total TreeCount.records s.trees
def digits := total TreeCount.digits s.trees
def inspected := total TreeCount.inspected s.trees
def raw := total TreeCount.roots s.trees
def scoreBits := ScalarBounds.bits s.captured
def reverseSlots := if 0 < s.captured then s.records * s.cut else 0
def tickets := fun n => if 0 < s.captured then s.records * (Nat.pow n 3 + 2) else 0
def routing := s.digits * (2 * s.depth + 1)

/-- Local equalities and bounds, including the empty-reader convention.
Rank refers to this forest, cut to the projection that supplied its child. -/
structure Valid (n b H : ℕ) : Prop where
  rank_le : s.rank ≤ n
  removed : 0 < s.cut
  cut_le : s.cut ≤ s.rank
  generations : s.depth ≤ maxDepth n
  suffix : s.captured ≤ rows n b s.out
  width : s.scalar ≤ H
  ticket : s.ticketBits ≤ 2 * s.scoreBits + n^3 + 3
  payload_eq : s.payload = mark n s.cut s.captured s.ticketBits s.scalar
  shape : Shape s.rank s.inner (Regime.pad n) (Cover.repetitions s.rank (Regime.pad n) b) s.trees
  retained : s.kept ≤ s.raw
  request : s.fresh = s.records * (s.payload + route s.depth)

variable {s} {n b H : ℕ}

namespace Valid

variable (h : s.Valid n b H)
include h

theorem reps :
    s.repetitions = 16 * 2 ^ padding n * (s.rank + padding n + b + 1) := by
  rw [repetitions, h.shape.trees, Regime.pad_eq, Cover.repetitions_eq]

theorem count : s.records = rows n b s.rank := h.shape.records

theorem count_eq :
    s.records = 16 * 2 ^ (s.rank + 5 * padding n) * (s.rank + padding n + b + 1) :=
  h.count.trans (rows_eq ..)

theorem inspected_le : s.inspected ≤ s.records := h.shape.inspected

theorem raw_le : s.raw ≤ s.records := h.shape.roots

theorem kept_le : s.kept ≤ rows n b s.rank :=
  h.retained.trans (h.raw_le.trans_eq h.count)

theorem digits_eq : s.digits = s.records * s.depth := h.shape.digits

theorem digits_le : s.digits ≤ s.records * maxDepth n :=
  h.digits_eq.trans_le (Nat.mul_le_mul_left _ h.generations)

theorem score_le : s.scoreBits ≤ indexCap n b s.out := bits_le h.suffix

theorem precision_le : precision n s.captured ≤ indexCap n b s.out + n^3 + 3 :=
  Nat.add_le_add_right (Nat.add_le_add_right h.score_le _) _

theorem ticket_le : s.ticketBits ≤ 2 * indexCap n b s.out + n^3 + 3 :=
  h.ticket.trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 h.score_le) _) _)

theorem payload_le : s.payload ≤ markCap n (indexCap n b s.out) s.cut H :=
  h.payload_eq.trans_le ((mark_le h.ticket).trans (markCap_mono n h.score_le le_rfl h.width))

theorem record_le : s.payload + route s.depth ≤ unitBits n b H := by
  have hr := h.cut_le.trans h.rank_le
  have ho : s.out ≤ n := (Nat.sub_le ..).trans h.rank_le
  exact Nat.add_le_add (h.payload_le.trans
    (markCap_mono n (indexCap_mono n b ho) hr le_rfl))
    (route_mono (h.generations.trans_eq (Regime.height_eq n).symm))

theorem fresh_le : s.fresh ≤ s.records * unitBits n b H :=
  h.request.trans_le (Nat.mul_le_mul_left _ h.record_le)

theorem empty (hz : s.captured = 0) :
    s.payload = 0 ∧ s.fresh = s.routing ∧ s.reverseSlots = 0 ∧ s.tickets n = 0 := by
  have h0 : s.payload = 0 := by rw [h.payload_eq, hz]; rfl
  rw [h.request, h0, Nat.zero_add, routing, h.digits_eq, Nat.mul_assoc]
  exact ⟨rfl, rfl, by rw [reverseSlots, hz]; rfl, by rw [tickets, hz]; rfl⟩

/-- A disjoint partition of the requested block, including the route of
every record which never reaches the stopped loop. -/
theorem split :
    s.fresh = s.tickets n * s.ticketBits +
      s.reverseSlots * ScalarBounds.tapeBound s.scalar (n^3) + s.routing := by
  by_cases hp : 0 < s.captured
  · rw [h.request, h.payload_eq, mark, ite_eq_left hp, tickets, reverseSlots,
      ite_eq_left hp, ite_eq_left hp, routing, h.digits_eq, route]
    simp only [Nat.pow_eq]
    ring
  · obtain ⟨_, he, hr, ht⟩ := h.empty (Nat.eq_zero_of_not_pos hp)
    rw [he, hr, ht, Nat.zero_mul, Nat.zero_mul, Nat.zero_add]

end Valid
end Slot

namespace Call

variable {p n b H : ℕ} (C : Call p)

/-- Read the observations at the exact tape and the same target variance
as used by the continuation. -/
def measured (n b : ℕ) (q : ℚ) (xs : C.Output n) (x : Front.Bits (C.request n b xs)) :
    List (Vec C.rank) × Slot :=
  let ys := C.result n b q xs x
  (ys, ⟨C.rank, C.cut n, C.inner n, xs.length, C.width n, C.ticketWidth n xs,
    (C.reader n xs).bits,
    forest (C.inner n) (Regime.pad n) (C.reps n b) (C.reader n xs).sample x,
    ys.length, C.request n b xs⟩)

def slot (n b : ℕ) (q : ℚ) (xs : C.Output n) (x : Front.Bits (C.request n b xs)) : Slot :=
  (C.measured n b q xs x).2

theorem slot_raw (n b : ℕ) (q : ℚ) (xs : C.Output n) (x : Front.Bits (C.request n b xs)) :
    (C.slot n b q xs x).raw = (C.raw n b xs x).length := forest_roots ..

theorem slot_valid (hm : C.rank ≤ n) (hv : 0 < C.variance) (hk : 0 < C.cut n)
    (hw : C.width n ≤ H) (q : ℚ) {xs : C.Output n} (hc : xs.length ≤ rows n b (C.out n))
    (x : Front.Bits (C.request n b xs)) : (C.slot n b q xs x).Valid n b H := by
  have hn := hk.trans_le ((C.cut_le n).trans hm)
  have hq : 0 < C.scale n := variance_pos hv _ _
  have hs := shape (C.inner n) (Regime.pad n) (C.reps n b) (C.reader n xs).sample x
  refine ⟨hm, hk, C.cut_le n, C.depth hn, hc, hw, ticket_le _ _ _ hq _ xs,
    C.reader_eq n xs, hs, ?_, ?_⟩
  · rw [slot_raw]
    exact (C.result_spec n b q xs x).2.1.length_le
  · exact (C.request_eq n b xs).trans
      (congrArg (· * ((C.reader n xs).bits + route (C.inner n + 1))) hs.records.symm)

end Call

#print axioms Slot.out
#print axioms Slot.depth
#print axioms Slot.repetitions
#print axioms Slot.records
#print axioms Slot.inspected
#print axioms Slot.raw
#print axioms Slot.digits
#print axioms Slot.scoreBits
#print axioms Slot.tickets
#print axioms Slot.reverseSlots
#print axioms Slot.routing
#print axioms Call.measured
#print axioms Call.slot
#print axioms Call.slot_raw
#print axioms Call.slot_valid
#print axioms Slot.Valid.split
#print axioms Slot.Valid.fresh_le
#print axioms Slot
#print axioms Slot.Valid
#print axioms Slot.Valid.reps
#print axioms Slot.Valid.count
#print axioms Slot.Valid.count_eq
#print axioms Slot.Valid.inspected_le
#print axioms Slot.Valid.raw_le
#print axioms Slot.Valid.kept_le
#print axioms Slot.Valid.digits_eq
#print axioms Slot.Valid.digits_le
#print axioms Slot.Valid.score_le
#print axioms Slot.Valid.precision_le
#print axioms Slot.Valid.ticket_le
#print axioms Slot.Valid.payload_le
#print axioms Slot.Valid.record_le
#print axioms Slot.Valid.empty

end CVPRelease.ForestCost
