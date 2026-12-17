import ExactCVP.ReleaseTileCountRun

/-!
# Agreement with supported Split executions

A nonempty problem uses any real Split search on those dimensions.
The ordered record list includes aborted trials as well as successful
ones. An empty dimension has no block and needs no fallback point.
-/

namespace CVPRelease.TileCount

open CVP.BlockSearch BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- The number of entries of one execution, with no solver success condition. -/
inductive RecordLength (n v : ℕ) (Z : Program) (τ : ℕ → ℕ) : (ℕ × ℕ) → ℕ → Prop
  | empty {x y : ℕ} (h : x = 0 ∨ y = 0 ∨ v = 0) : RecordLength n v Z τ (x,y) 0
  | search {x y : ℕ} (S : Split.Search x y v (side n)) (es : List S.Entry)
      (supported : es ∈ (S.records Z τ).support) : RecordLength n v Z τ (x,y) es.length

variable {n v b p base : ℕ} {Z : Program} {τ : ℕ → ℕ}
    {xs : Rows} {lengths : List ℕ} {m : Memory} {w : Window}

theorem RecordLength.schedule {row : ℕ × ℕ} {l : ℕ} (h : RecordLength n v Z τ row l) :
    (Split.schedule row.1 row.2 v (side n)).length = l := by
  cases h with
  | empty h =>
    rw [Split.schedule_length]
    rcases h with h | h | h <;> simp [h, blocks_zero]
  | search S es supported =>
    rw [← ((S.records_support Z τ es).mp supported).1, List.length_map]

/-- These executions exist for every stream, even if it mixes empty
and nonempty groups. For existence one may use integer zero tables. -/
theorem lengths_exist (n v : ℕ) (Z : Program) (τ : ℕ → ℕ) (xs : Rows) :
    ∃ lengths, List.Forall₂ (RecordLength n v Z τ) xs lengths := by
  induction xs with
  | nil => exact ⟨[], .nil⟩
  | cons row xs ih =>
    obtain ⟨x,y⟩ := row
    obtain ⟨ls, tail⟩ := ih
    by_cases zero : x = 0 ∨ y = 0 ∨ v = 0
    · exact ⟨0 :: ls, .cons (.empty zero) tail⟩
    let S := Split.integer (a := x) (b := y) (c := v) (d := 1)
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
      (by omega) (by omega) (by omega) (side_pos n)
    obtain ⟨es, support⟩ := (S.records Z τ).support_nonempty
    exact ⟨es.length :: ls, .cons (.search S es support) tail⟩

theorem schedules_records (h : List.Forall₂ (RecordLength n v Z τ) xs lengths) :
    scheduleCount n v xs = lengths.sum := by
  unfold scheduleCount
  induction h with
  | nil => rfl
  | cons head _ ih => rw [List.map_cons, List.sum_cons, head.schedule, ih, List.sum_cons]

/-- A single returned word agrees with all possible supported execution
lengths, for all closed solvers and clocks. These are conclusions only
and do not participate in the input, loop invariant or fuel. -/
theorem counter_records (r : Room w n (countBits b)) (hv : v < 2^b)
    (rank : m 200 = (n : ℤ)) (depth : m 204 = (v : ℤ)) (s : Stream w b m p base xs) :
    Runs w counter m (fuel n xs.length) (footprint p) (fun u =>
      Measured w (countBits b) u p (scheduleCount n v xs) ∧
      ∀ Z τ lengths, List.Forall₂ (RecordLength n v Z τ) xs lengths →
        u p = (lengths.sum : ℤ)) := by
  apply (counter_run r hv rank depth s).result
  intro u _ h
  rw [total_schedules] at h
  exact ⟨h, fun _ _ _ runs => (schedules_records runs) ▸ h.word⟩

#print axioms RecordLength.schedule
#print axioms lengths_exist
#print axioms schedules_records
#print axioms counter_records

end CVPRelease.TileCount
