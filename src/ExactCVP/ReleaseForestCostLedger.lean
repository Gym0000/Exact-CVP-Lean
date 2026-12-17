import ExactCVP.ReleaseForestCostHistory

/-!
# Joining the table lengths at adjacent levels

The first two indices after the budgets are the rank and length at the
bottom of the recursion. Full executions have bottom indices 0 and 1.
Truncated executions can instead start with an empty list at any rank.
-/

namespace CVPRelease.ForestCost

open CVP CVP.Parameters CVP.IntegerAveraging

/-- Each adjacency is an exact equality of two ranks and two lengths.
In particular no multiplicity of the outer forest appears in the tail. -/
inductive Ledger (n b H e a : ℕ) : ℕ → ℕ → List Slot → Prop
  | base : Ledger n b H e a e a []
  | push {s : Slot} {ss : List Slot} (one : s.Valid n b H)
      (rest : Ledger n b H e a s.out s.captured ss) :
      Ledger n b H e a s.rank s.kept (s :: ss)

variable {p n b H f e a r L : ℕ} {C : Call p} {ys : C.Output n} {ss : List Slot}

/-- All fuel settings, with a precise alternative for exhaustion. -/
theorem History.ledger (h : History n b f C ys ss)
    (hm : C.rank ≤ n) (hv : 0 < C.variance) (hw : Call.peak n f C ≤ H) :
    ∃ e a, Ledger n b H e a (C.out n) ys.length ss ∧
      ((e = 0 ∧ a = 1) ∨ (a = 0 ∧ f ≤ C.out n)) := by
  induction h with
  | exhausted => exact ⟨_, _, .base, .inr ⟨rfl, Nat.zero_le _⟩⟩
  | @stop f D move =>
    exact ⟨_, _, .base, .inl ⟨(D.stopped n).mp move, rfl⟩⟩
  | @emit f D u xs logs move prev x ih =>
    obtain ⟨_, hu, hk, drop⟩ := D.progress hm hv move
    rw [D.peak_step move] at hw
    have hn := (D.out_le n).trans hm
    obtain ⟨e, a, link, terminal⟩ := ih hn hu (le_trans (le_max_right ..) hw)
    have hslot := (D.child n u).slot_valid hn hu hk (le_trans (le_max_left ..) hw)
      (D.scale n) prev.output.2 x
    refine ⟨e, a, .push hslot link, ?_⟩
    rcases terminal with ht | ⟨ha, hf⟩
    · exact .inl ht
    · exact .inr ⟨ha, Nat.lt_of_le_of_lt hf drop⟩

theorem History.complete (h : History n b f C ys ss)
    (hm : C.rank ≤ n) (hv : 0 < C.variance) (hw : Call.peak n f C ≤ H)
    (hf : C.out n < f) : Ledger n b H 0 1 (C.out n) ys.length ss := by
  obtain ⟨e, a, link, (⟨rfl, rfl⟩ | ⟨_, bad⟩)⟩ := h.ledger hm hv hw
  · exact link
  · exact (Nat.not_le.mpr hf bad).elim

/-- The deterministic list of all cut sizes is the supplied Projector
schedule. The initial cut does not itself generate a forest. -/
theorem History.schedule (h : History n b f C ys ss)
    (hm : C.rank ≤ n) (hv : 0 < C.variance) (hf : C.out n < f) :
    Projector.scheduleAux n f (Projector.squares C.basis) C.variance =
      C.cut n :: ss.map Slot.cut := by
  induction h with
  | exhausted => exact (Nat.not_lt_zero _ hf).elim
  | @stop f D move =>
    change (Next.step (Projector.squares D.basis) D.variance n).variance = none at move
    rw [Projector.scheduleAux]
    rw [move]
    rfl
  | @emit f D u xs logs move prev x ih =>
    obtain ⟨_, hu, _, drop⟩ := D.progress hm hv move
    have tail := ih ((D.out_le n).trans hm) hu (drop.trans_le (Nat.le_of_lt_succ hf))
    change (Next.step (Projector.squares D.basis) D.variance n).variance = some u at move
    rw [Projector.scheduleAux]
    rw [move, ← Projector.squares_image]
    exact congrArg (D.cut n :: ·) tail

namespace Ledger

variable (h : Ledger n b H e a r L ss)
include h

theorem each : ∀ s ∈ ss, s.Valid n b H := by
  induction h with
  | base => simp
  | push one _ ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | tail
    · exact one
    · exact ih s tail

/-- The returned length followed by the captures lists every table
exactly once, including the bottom return. -/
theorem lengths : L :: ss.map Slot.captured = ss.map Slot.kept ++ [a] := by
  induction h with
  | base => rfl
  | push one _ ih => exact congrArg (_ :: ·) ih

theorem ranks : r :: ss.map Slot.out = ss.map Slot.rank ++ [e] := by
  induction h with
  | base => rfl
  | push one _ ih => exact congrArg (_ :: ·) ih

theorem capture_sum : L + total Slot.captured ss = total Slot.kept ss + a := by
  have eq := congrArg List.sum h.lengths
  simpa only [total_eq, List.sum_cons, List.sum_append, List.sum_nil, Nat.add_zero] using eq

theorem cuts : total Slot.cut ss + e = r := by
  induction h with
  | base => exact Nat.zero_add _
  | @push s ss one _ ih =>
    rw [total_cons, Nat.add_assoc, ih]
    exact Nat.add_sub_of_le one.cut_le

theorem count : ss.length + e ≤ r := by
  induction h with
  | base => exact le_of_eq (Nat.zero_add _)
  | @push s ss one _ ih =>
    have hk := one.removed
    unfold Slot.out at ih
    have := one.cut_le
    rw [List.length_cons]
    omega

theorem rank_le : ∀ s ∈ ss, s.rank ≤ r := by
  induction h with
  | base => simp
  | @push t ts one _ ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | tail
    · exact le_rfl
    · exact (ih s tail).trans (Nat.sub_le ..)

theorem descending : ss.Pairwise (fun s t => t.rank < s.rank) := by
  induction h with
  | base => exact .nil
  | @push s ss one rest ih =>
    exact .cons (fun t ht => (rest.rank_le t ht).trans_lt
      (Nat.sub_lt (one.removed.trans_le one.cut_le) one.removed)) ih

theorem records_eq : total Slot.records ss = total (rows n b) (ss.map Slot.rank) := by
  induction h with
  | base => rfl
  | push one _ ih => rw [total_cons, List.map_cons, total_cons, one.count, ih]

/-- Geometric summation with both endpoints retained. A cut of exactly
one already pays for the smaller tail. -/
theorem geometric : total Slot.records ss + 2 * rows n b e ≤ 2 * rows n b r := by
  induction h with
  | base => exact le_of_eq (Nat.zero_add _)
  | @push s ss one _ ih =>
    have drop : s.out < s.rank := Nat.sub_lt (one.removed.trans_le one.cut_le) one.removed
    rw [total_cons, one.count, Nat.add_assoc, two_mul (rows n b s.rank)]
    exact Nat.add_le_add_left (ih.trans (rows_double n b drop)) _

theorem records_le : total Slot.records ss ≤ 2 * rows n b r :=
  (Nat.le_add_right ..).trans h.geometric

theorem fresh_le : total Slot.fresh ss ≤ total Slot.records ss * unitBits n b H :=
  total_factor fun s hs => (h.each s hs).fresh_le

theorem fresh_sum :
    total Slot.fresh ss =
      total (fun s => s.tickets n * s.ticketBits) ss +
      total (fun s => s.reverseSlots * ScalarBounds.tapeBound s.scalar (n^3)) ss +
      total Slot.routing ss := by
  induction h with
  | base => rfl
  | push one _ ih =>
    rw [total_cons, total_cons, total_cons, total_cons, one.split, ih]
    omega

end Ledger

#print axioms History.ledger
#print axioms History.complete
#print axioms History.schedule
#print axioms Ledger.lengths
#print axioms Ledger.cuts
#print axioms Ledger.descending
#print axioms Ledger.geometric
#print axioms Ledger.fresh_le
#print axioms Ledger.fresh_sum
#print axioms Ledger
#print axioms Ledger.each
#print axioms Ledger.ranks
#print axioms Ledger.capture_sum
#print axioms Ledger.count
#print axioms Ledger.rank_le
#print axioms Ledger.records_eq
#print axioms Ledger.records_le

end CVPRelease.ForestCost
