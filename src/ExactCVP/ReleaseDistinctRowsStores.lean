import ExactCVP.ReleaseDistinctRowsAccess

/-! # Values of the indirect stores in chronological execution order -/

namespace CVPRelease.DistinctRows

open Split (IntTable)

open Edge (Log loopLog)
open PackRows (forward)

def stored : Option Chunks.Access → List ℤ
  | some (.write _ z) => [z]
  | _ => []

variable {n p : ℕ}

/-- A descending loop that addresses the next element from the left
emits the concatenation of its per-element store lists. -/
theorem loop_stored {α : Type*} (xs : List α) (emit : α → List ℤ) {f : Fin n → Log}
    (len : xs.length = n)
    (body : ∀ i : Fin n, (f i).flatMap stored =
      emit (xs.get ⟨(forward i).val, by rw [len]; exact (forward i).isLt⟩)) :
    (loopLog f n le_rfl).flatMap stored = xs.flatMap emit := by
  suffices aux : ∀ j (hj : j ≤ n),
      (loopLog f j hj).flatMap stored = (xs.drop (n-j)).flatMap emit by
    simpa using aux n le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    simp [loopLog, stored, List.drop_of_length_le len.le]
  | succ j ih =>
    intro hj
    have lt : n-(j+1) < xs.length := by omega
    rw [loopLog, List.flatMap_append, List.flatMap_append, List.flatMap_append,
      body, ih, List.drop_eq_getElem_cons lt, show n-(j+1)+1 = n-j by omega]
    simp [stored, forward, List.get_eq_getElem]

theorem rowLog_stored (a b : ℕ) (x : Fin p → ℤ) :
    (rowLog a b x).flatMap stored = List.ofFn x := by
  have h := loop_stored (List.ofFn x) (fun z => [z]) (f := moveLog a b x)
    List.length_ofFn (by intro i; simp [moveLog, stored, List.get_eq_getElem])
  simpa [rowLog] using h

/-- The complete signed output, in the order of the actual stores.
Neither the pointer arithmetic nor the ID load contributes a word. -/
theorem gatherLog_stored (src ids dst : ℕ) (Y : IntTable n p) (ys : List (Fin n)) :
    (gatherLog src ids dst Y ys).flatMap stored = (ys.map Y).flatMap List.ofFn := by
  rw [gatherLog, List.flatMap_append]
  change (loopLog _ _ _).flatMap stored = _
  apply loop_stored (ys.map Y) List.ofFn (List.length_map _)
  intro i
  simp [visitLog, pickLog, stored, List.replicate_succ, rowLog_stored, List.get_eq_getElem]

theorem distinct_stores {w : ℕ} {X : IntTable n p} (fit : Edge.FitsTable w X) (B : Bases) :
    (gatherLog B.source B.ids B.dest X (chosen w X)).flatMap stored =
      (TableRows.distinct (List.ofFn X)).flatMap List.ofFn := by
  rw [gatherLog_stored, chosen_order fit]

#print axioms gatherLog_stored
#print axioms distinct_stores

end CVPRelease.DistinctRows
