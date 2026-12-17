import ExactCVP.ReleaseForestCostSupport
import ExactCVP.ReleaseForestCostWork

/-!
# End-to-end bounds and the first admissible projection

The input rank can be smaller than the rank used to set the padding.
The general report uses only the rank cap and positive variance. The
initial rank improvement uses the supplied reduction theorem separately.
-/

namespace CVPRelease.ForestCost

open CVP CVP.Parameters CVP.ListCard CVP.IntegerAveraging CVP.GaussianMass

variable {p m n b f H r d : ℕ} {C : Call p} {ys : C.Output n} {ss : List Slot}

/-- The precise public output, with its full history and deterministic
projection schedule. The log is ordered from the largest to the smallest
forest, so the terminal singleton is the last entry in the length chain. -/
structure Report (C : Call p) (n b H : ℕ) (ys : C.Output n) (ss : List Slot) : Prop where
  history : History n b (C.rank+1) C ys ss
  schedule : Projector.schedule C.basis C.variance n = C.cut n :: ss.map Slot.cut
  inventory : Inventory n b H (C.out n) ys.length ss
  nodup : ys.Nodup
  length : ys.length ≤ rows n b (C.out n)
  size : ys.length.size ≤ indexCap n b (C.out n)

theorem History.report (h : History n b (C.rank+1) C ys ss)
    (hm : C.rank ≤ n) (hp : 0 < C.variance) (hw : Call.peak n (C.rank+1) C ≤ H) :
    Report C n b H ys ss := by
  have hf := Nat.lt_succ_of_le (C.out_le n)
  refine ⟨h, ?_, (h.complete hm hp hw hf).inventory, h.output.1, h.output.2, h.length_bits.2⟩
  rw [Projector.schedule, RationalChart.Exact.tabulate_eq]
  exact h.schedule hm hp hf

theorem report_iff (hm : C.rank ≤ n) (hp : 0 < C.variance)
    (hw : Call.peak n (C.rank+1) C ≤ H) :
    ys ∈ (RecPlan.build RecPlan.fair n b C.basis C.target C.variance).support ↔
      ∃ ss, Report C n b H ys ss := by
  constructor
  · intro hy
    obtain ⟨logs, h⟩ := history_of_support (C := C) (f := C.rank+1) (n := n) (b := b) hy
    exact ⟨logs, h.report hm hp hw⟩
  · rintro ⟨_, h⟩
    exact h.history.support

theorem Report.calls (h : Report C n b H ys ss) :
    (Projector.schedule C.basis C.variance n).length = ss.length + 1 ∧
    ss.length ≤ C.out n ∧ C.cut n + total Slot.cut ss = C.rank := by
  rw [h.schedule, List.length_cons, List.length_map, h.inventory.cuts]
  exact ⟨rfl, h.inventory.emits, Nat.add_sub_of_le (C.cut_le n)⟩

theorem Report.at_rank (h : Report C n b H ys ss) (hr : C.out n ≤ r) :
    ys.length ≤ rows n b r ∧ ys.length.size ≤ indexCap n b r ∧
    ss.length ≤ r ∧ (∀ s ∈ ss, s.rank ≤ r) ∧
    total Slot.captured ss ≤ rows n b r ∧
    total Slot.raw ss ≤ 32 * 2 ^ (r + 5 * padding n) * (r + padding n + b + 1) ∧
    total Slot.records ss ≤ recordBudget n b r ∧
    total Slot.fresh ss ≤ tapeBudget n b H r := by
  have inv := h.inventory
  have records := inv.record_budget.trans (recordBudget_mono n b hr)
  have paid := inv.scores.trans (records.trans (Nat.sub_le ..))
  exact ⟨h.length.trans (rows_mono n b hr), h.size.trans (indexCap_mono n b hr),
    inv.emits.trans hr, fun s hs => (inv.levels s hs).2.trans hr,
    Nat.le_of_mul_le_mul_left paid (by decide : 0 < 2),
    inv.raw.trans (records.trans (recordBudget_le ..)), records,
    inv.tape_budget.trans (tapeBudget_mono n b H hr)⟩

/-- A bound on every returned length and the width of its counter. This
includes the terminal singleton and every intermediate retained list. -/
theorem Report.returns (h : Report C n b H ys ss) :
    ∀ L ∈ ys.length :: ss.map Slot.captured,
      L ≤ rows n b (C.out n) ∧ L.size ≤ indexCap n b (C.out n) := by
  intro L hL
  rcases List.mem_cons.mp hL with rfl | hx
  · exact ⟨h.length, h.size⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  obtain ⟨one, hr⟩ := h.inventory.levels s hs
  have ho : s.out ≤ C.out n := (Nat.sub_le ..).trans hr
  exact ⟨one.suffix.trans (rows_mono n b ho),
    (ScalarBounds.bits_eq_size _).symm.trans_le (one.score_le.trans (indexCap_mono n b ho))⟩

/-- A lower doubling-ratio bound suffices for the initial cut. -/
theorem saving (C : Call p) (ready : Projector.Ready C.basis n) (hp : 0 < C.variance)
    (low : 16 * (d : ℝ) ≤ logRatio (groupOf C.basis) (Real.sqrt C.variance)) :
    16*d ≤ C.cut n ∧ C.out n + 16*d ≤ C.rank ∧
      C.out n ≤ C.rank - 16*d ∧ C.out n ≤ n - 16*d := by
  have h := Projector.chosen_projection C.basis C.variance ready hp
  have hk : 16*d ≤ C.cut n := (h.2.2.2.2.2 d low).2.1
  have hle := C.cut_le n
  have hm : C.rank ≤ n := ready.budget
  unfold Call.out
  omega

/-- Direct interface to the grid predicate, with no additional positivity
or accuracy hypothesis. -/
theorem admissible (C : Call p) (ready : Projector.Ready C.basis n)
    (ad : Grid.Admissible (groupOf C.basis) d (Real.sqrt C.variance)) :
    0 < C.variance ∧ 16*d ≤ C.cut n ∧ C.out n + 16*d ≤ C.rank ∧
      C.out n ≤ C.rank - 16*d ∧ C.out n ≤ n - 16*d := by
  have hp : 0 < C.variance := Rat.cast_pos.mp (Real.sqrt_pos.mp ad.1)
  exact ⟨hp, saving C ready hp ad.2.1⟩

/-- Besides the geometric budget at rank m-16d, this version removes
16d from the exponent without using truncated subtraction in that exponent. -/
theorem Report.scaled (h : Report C n b H ys ss) (hs : C.out n + 16*d ≤ C.rank) :
    2^(16*d) * total Slot.records ss ≤
      32 * 2 ^ (C.rank + 5 * padding n) * (C.rank + padding n + b + 1) ∧
    2^(16*d) * total Slot.fresh ss ≤
      32 * 2 ^ (C.rank + 5 * padding n) * (C.rank + padding n + b + 1) * unitBits n b H := by
  have le := h.inventory.record_budget.trans (recordBudget_le ..)
  have main : 2^(16*d) * total Slot.records ss ≤
      32 * 2 ^ (C.rank + 5 * padding n) * (C.rank + padding n + b + 1) := by
    refine (Nat.mul_le_mul_left _ le).trans ?_
    calc
      _ = 32 * 2 ^ (16*d + (C.out n + 5 * padding n)) * (C.out n + padding n + b + 1) := by
        rw [pow_add 2 (16*d)]
        ring
      _ ≤ _ := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)
  refine ⟨main, (Nat.mul_le_mul_left _ h.inventory.bit_bound).trans ?_⟩
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ main

#print axioms History.report
#print axioms report_iff
#print axioms Report.calls
#print axioms Report.returns
#print axioms Report.at_rank
#print axioms saving
#print axioms admissible
#print axioms Report.scaled
#print axioms Report

end CVPRelease.ForestCost
