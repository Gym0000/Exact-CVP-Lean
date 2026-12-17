import ExactCVP.ReleaseDistinct
import ExactCVP.ReleaseTableRows
import ExactCVP.ReleaseStableLastBoundary

/-!
# Stable physical last-occurrence deduplication

The fixed text `stableLast` needs only a table of u natural keys below 2^b
and a descriptor. Put the key address in 200, the work address in 201,
u in 202, the output address in 204 and b in 206. Each range has u words.
The work and output contents are arbitrary. The program returns the count
in 22, the increasing list of surviving original IDs at the output address,
and a membership flag for every original ID at the work address.

* `stableLast_run` uses the existing radix layout and packed width conditions.
  `stableLast_run_width` accepts the single sufficient bound `wordBits u b`.
  `stableLast_placed` projects the arbitrary-placement and time guarantees.
* `restore_output_run` can be used on its own after a reversed-ID sort and
  distinct scan. It needs neither the original keys nor any initial flags.
* `stableLast_pwFilter_run` handles a general comparison of payloads.
  `stableLast_rows_run` identifies the exact order of TableRows.distinct,
  including the physical ID at every returned position. Key creation and
  any subsequent copying of payloads are separate operations.
-/

namespace CVPRelease.StableLast

open CVP.IntegerAveraging
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib.Compose (Runs)

variable {d u src ids out b : ℕ} {w : Window} {m : LinftySVP.Algorithm.Memory}

/-- A table in original ID order can be given as a function. Key order
need have no relation to any ordering of the vectors. -/
theorem map_vectors (g : Fin u → Vec d) {f : Fin u → ℕ}
    (eq : ∀ i j, f i = f j ↔ g i = g j) :
    (lastIDs f).map g = TableRows.distinct (List.ofFn g) := by
  rw [List.ofFn_eq_map]
  apply map_pwFilter
  exact fun i j => not_congr ((eq i j).trans List.ofFn_inj.symm)

/-- Reading the original list through the returned IDs implements precisely
the right-to-left comparison of all signed coordinates. -/
theorem map_rows (l : List (Vec d)) {key : Fin l.length → ℕ}
    (eq : ∀ i j, key i = key j ↔ l.get i = l.get j) :
    (lastIDs key).map (TableRows.row l) = TableRows.distinct l := by
  apply map_get_pwFilter
  exact fun i j => not_congr ((eq i j).trans List.ofFn_inj.symm)

/-- Charged end-to-end theorem for integer vectors. The representation
assumption concerns only collisions in the given table. No ranking,
encoding algorithm or injectivity of the input list is needed. -/
theorem stableLast_rows_run (l : List (Vec d)) {key : Fin l.length → ℕ}
    (eq : ∀ i j, key i = key j ↔ l.get i = l.get j)
    (lay : Layout w src ids out l.length b) (bound : ∀ i, key i < 2^b)
    (input : Input m src ids out b key) :
    Runs w stableLast m (ticks l.length b) (Distinct.sortDistinctWrites ids out l.length)
      (fun v => Result m src ids out b key v ∧
        (lastIDs key).map (TableRows.row l) = TableRows.distinct l ∧
        Indexes v out (TableRows.row l) (· ≠ ·) (TableRows.distinct l)) := by
  have order := map_rows l eq
  apply (stableLast_run_width lay bound input).result
  intro v _ result
  exact ⟨result, order, result.output.indexes (TableRows.row l)
    (fun i j => (not_congr (eq i j)).mp) order⟩

/-- At rank zero all vectors compare equal. Even here the selected ID
is the final input position. -/
theorem rank_zero (g : Fin (u+1) → Vec 0) :
    lastIDs (fun _ : Fin (u+1) => 0) = [Fin.last u] ∧
    TableRows.distinct (List.ofFn g) = [g (Fin.last u)] := by
  have eq := map_vectors g (f := fun _ => 0) (by
    intro i j
    exact iff_of_true rfl (funext fun k => Fin.elim0 k))
  have ids := lastIDs_constant (g := fun _ : Fin (u+1) => 0) (fun _ => rfl)
  rw [← eq, ids]
  exact ⟨rfl, rfl⟩

-- Executable definitions and fixed machine texts.
#print axioms backward
#print axioms lastIDs
#print axioms flagged
#print axioms inOrder
#print axioms ticks
#print axioms wordBits
#print axioms reverseIDs
#print axioms prepare
#print axioms Distinct.sortDistinct
#print axioms front
#print axioms clear
#print axioms scatter
#print axioms markAll
#print axioms compact
#print axioms restore
#print axioms stableLast
#print axioms stableLast_clean
#print axioms stableLast_size
#print axioms restore_size

-- Order, physical runs and cost.
#print axioms mem_lastIDs
#print axioms reverse_first
#print axioms inOrder_eq
#print axioms lastIDs_card
#print axioms map_projection
#print axioms map_vectors
#print axioms map_rows
#print axioms prepare_run
#print axioms reverseIDs_run
#print axioms clear_run
#print axioms scatter_run
#print axioms markAll_run
#print axioms compact_run
#print axioms restore_run
#print axioms restore_output_run
#print axioms restore_output_run_linear
#print axioms front_run
#print axioms finish_run
#print axioms Output.last_at
#print axioms Output.increasing
#print axioms Output.count_eq_card
#print axioms wordBits_eq_size
#print axioms ticks_le
#print axioms stableLast_run_by_length
#print axioms stableLast_run
#print axioms stableLast_run_width
#print axioms stableLast_placed
#print axioms stableLast_pwFilter_run
#print axioms stableLast_rows_run

-- Boundary results.
#print axioms empty_run
#print axioms zeroBits_run
#print axioms lastIDs_injective
#print axioms Boundary.projected_records
#print axioms Boundary.repeated_IDs
#print axioms Boundary.empty_at_limit
#print axioms Boundary.sample_run
#print axioms rank_zero

end CVPRelease.StableLast
