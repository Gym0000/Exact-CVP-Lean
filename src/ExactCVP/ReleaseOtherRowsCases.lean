import ExactCVP.ReleaseOtherRowsTest

/-! # Concrete edge cases and a caller with a nonzero entry PC -/

namespace CVPRelease.OtherRows

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)

namespace Test

theorem empty_occurrences (s : Memory) :
    Runs (window 268 0) rowsText (install s (consecutive 258 0 2 2) 0 2 2)
      7 (insert 256 setupWrites) (fun z =>
        Args (consecutive 258 0 2 2) 0 2 2 z ∧
        ∀ j, 256 < j → z j = install s (consecutive 258 0 2 2) 0 2 2 j) :=
  (empty (consecutive_layout (by decide) (by decide) (by decide)) (installed ..)).1

/-- Both rows start at the same address when the source stride is zero.
The two corrected output slots must still be written separately. -/
theorem zero_columns (s : Memory) :
    Runs (window 261 2) rowsText (install (s.update 258 (-3)) (consecutive 258 2 1 0) 2 1 0)
      111 (writes (consecutive 258 2 1 0) 2 1 0) (fun z =>
        z 258 = -3 ∧ z 259 = 6 ∧ z 260 = 6) := by
  let C : Twice.Cleared 1 0 := ⟨0,0,fun _ => -3⟩
  let b := consecutive 258 2 1 0
  have l : Layout (window 261 2) b 2 1 0 := consecutive_layout (by decide) (by decide) (by decide)
  have d : Entry b C (0 : IntTable 2 0) 0 (install (s.update 258 (-3)) b 2 1 0) := by
    refine ⟨installed .., fun _ j => Fin.elim0 j, fun j => Fin.elim0 j, fun _ j => Fin.elim0 j, ?_⟩
    intro j
    fin_cases j
    norm_num [b, consecutive, install, Finsupp.update_apply, C]
  have a : Bounds 2 C (0 : IntTable 2 0) 0 :=
    ⟨fun _ j => Fin.elim0 j, fun j => Fin.elim0 j, fun _ j => Fin.elim0 j,
      fun _ => by change bits (-3) ≤ 2; decide⟩
  obtain ⟨_, path, res, _⟩ := rows_exact l d a le_rfl
  refine path.runs ⟨res.input.second 0, ?_, ?_⟩
  · exact res.out 0 0
  · exact res.out 1 0

/-- The source and shift alias at 258. A zero-row image has no stores,
but its lifted input is still charged and physically written. -/
theorem zero_rows (s : Memory) :
    let b : Bases := ⟨258,258,258,260,259,260⟩
    Runs (window 260 2) rowsText (install (s.update 258 (-2)) b 1 0 1)
      44 (writes b 1 0 1) (fun z => z 258 = -2 ∧ z 260 = s 260) ∧
    Traffic (schedule b (⟨0,0,0⟩ : Twice.Cleared 0 1) (fun _ : Fin 1 => fun _ => -2)
      (fun _ => -2)) 2 1 := by
  intro b
  let C : Twice.Cleared 0 1 := ⟨0,0,0⟩
  let h := fun _ : Fin 1 => (-2 : ℤ)
  have l : Layout (window 260 2) b 1 0 1 := by
    refine ⟨by decide, ⟨by decide,by decide⟩, ⟨by decide,by decide⟩, ⟨by decide,by decide⟩,
      ⟨by decide,by decide⟩, ⟨by decide,by decide⟩, ⟨by decide,by decide⟩,
      by decide,by decide,by decide,by decide,by decide⟩
  have d : Entry b C (fun _ : Fin 1 => h) h (install (s.update 258 (-2)) b 1 0 1) := by
    refine ⟨installed .., fun i => Fin.elim0 i, ?_, ?_, fun i => Fin.elim0 i⟩
    · intro j
      fin_cases j
      norm_num [b, install, h, Finsupp.update_apply]
    · intro i j
      fin_cases i
      fin_cases j
      norm_num [b, install, h, Finsupp.update_apply]
  have fits : Fits 2 h := fun _ => by change bits (-2) ≤ 2; decide
  have a : Bounds 2 C (fun _ : Fin 1 => h) h :=
    ⟨fun i => Fin.elim0 i, fits, fun _ => fits, fun i => Fin.elim0 i⟩
  obtain ⟨_, path, res, _⟩ := rows_exact l d a le_rfl
  refine ⟨path.runs ⟨res.input.shift 0, ?_⟩, traffic ..⟩
  rw [(preserved l path.frame).high 260 (by decide) (by decide) (by decide), high _ _ _ _ _ (by decide)]
  simp

theorem zero_both (s : Memory) :
    let b := consecutive 258 3 0 0
    Runs (window 258 0) rowsText (install s b 3 0 0) 82 (writes b 3 0 0) (fun z =>
      Result b (⟨0,0,0⟩ : Twice.Cleared 0 0) (0 : IntTable 3 0) 0 z ∧
      ∀ j, 256 < j → z j = install s b 3 0 0 j) := by
  intro b
  exact both_zero (consecutive_layout (by decide) (by decide) (by decide))
    ⟨installed .., fun i => Fin.elim0 i, fun j => Fin.elim0 j,
      fun _ j => Fin.elim0 j, fun i => Fin.elim0 i⟩ le_rfl

def caller : Program := List.replicate 11 .halt ++ rowsProgram 11 ++ [.halt]

noncomputable def startState (t : State) : State :=
  {t with pc := 11, mem := entry t.mem target, halted := false}

theorem embedded : At caller 11 (rowsProgram 11) := by
  intro i hi
  rw [caller, List.getElem?_append_left (by simp; omega),
    List.getElem?_append_right (by simp)]
  simp

/-- Return before the caller's halt and check the actual last signed store. -/
theorem placed (t : State) :
    ∃ z, run caller 436 (startState t) = PMF.pure z ∧ z.pc = 87 ∧ z.halted = false ∧
      z.time ≤ t.time + bitCost 280 87 3 2 2 3 ∧
      TableAt z.mem 274 ![![18,-26],![-38,26],![18,-26]] ∧
      AtTick caller (startState t) 436 425 (.write 278 18) := by
  have a := bounds 0 target (by intro j; fin_cases j <;> decide)
  obtain ⟨z, ex, price, _⟩ := rows_bit_cost (t := startState t) (L := 87) layout
    (data t.mem 0 target) a rfl embedded (by change 11+76 ≤ 87; decide)
  have out := ex.output.out
  rw [right_values] at out
  exact ⟨z, ex.result, ex.pc, ex.live, price, out, (ex.correct_at 2 0).2.2⟩

#print axioms empty_occurrences
#print axioms zero_columns
#print axioms zero_rows
#print axioms zero_both
#print axioms caller
#print axioms placed

end Test
end CVPRelease.OtherRows
