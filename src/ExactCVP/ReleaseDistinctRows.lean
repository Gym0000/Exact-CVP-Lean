import ExactCVP.ReleaseStableLast
import ExactCVP.ReleasePackRows
import ExactCVP.ReleaseDistinctRowsPipeline
import ExactCVP.ReleaseDistinctRowsExamples

/-!
# Chronological deduplication of untagged signed rows

The 248-instruction returning text `distinctRows` uses cells 210 through
217 for the source, n, d, w, key array, work array, returned ID array and
destination. The three middle arrays have n words each. Both rectangular
tables have n*d words. No scratch initialization is needed. The count in
22 and the IDs at the address in 216 identify the surviving occurrences.
The output stride is d. Cells 220 through 255 are preserved at every tick.

* `distinctRows_from_memory` and `distinctRows_list_run` are the composable
  entries for raw signed cells and a given ordered list, respectively.
* `distinctRows_placed` applies to any sufficient window. For an explicit
  polynomial charge use `distinctRows_from_memory_placed` with the stated
  window payload. The program and the location in the caller remain arbitrary.
* `pipeline` exposes the transition into the gather at offset 222. Its
  observed stores are precisely the flattened distinct rows in list order.
* `mappedRows_projection_run` keeps whole records by a signed projection.
  Supply its separate resident payload pointer and stride in 218 and 219.
  These are scratch in the single-table entry.
-/

namespace CVPRelease.DistinctRows

open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)

variable {W : Window} {B : Bases} {n d w L : ℕ} {m v : Mem} {X : IntTable n d}

/-- The returned ID stream is a contiguous table of integer words. -/
theorem Result.ids (h : Result m B w X v) :
    WordsAt v B.ids ((chosen w X).map fun i => (i.val : ℤ)) := h.selected.output.words

/-- Every input occurrence has exactly one output rank for its row.
At that rank the physical original ID is the greatest matching one. -/
theorem Result.lastID (h : Result m B w X v) (fit : Edge.FitsTable w X) (i : Fin n) :
    ∃! j : Fin (chosen w X).length,
      X ((chosen w X).get j) = X i ∧ v (B.ids+j.val) = (((chosen w X).get j).val : ℤ) ∧
        ∀ r, X r = X i → r ≤ (chosen w X).get j := by
  have mem : PackRows.keys w X i ∈ (List.finRange n).map (PackRows.keys w X) :=
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  simpa only [chosen, PackRows.keys_eq_iff fit] using h.selected.output.last_at mem

/-- Raw memory and a sized window give a polynomial bound including
the price of all addressing, transfers and arithmetic. -/
theorem distinctRows_from_memory_placed {P : Prog} {s : CPU}
    (lay : Layout W B n d d) (args : Args s.mem B n d w)
    (fit : ∀ j < n*d, |s.mem (B.source+j)| < (2 : ℤ)^w) (sized : W.width = width n d w)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) (limit : s.pc+248 ≤ L) :
    let A := addrBits (max W.hi L)
    let rows := Edge.tableView s.mem B.source n d
    let xs := List.ofFn rows
    let kept := chosen w rows
    ∃ z k, Placed W L distinctRows P s z k (ticks n d w) (writes B n kept.length d) ∧
      z.pc = s.pc+248 ∧ Result s.mem B w rows z.mem ∧
      z.mem 22 = ((TableRows.distinct xs).length : ℤ) ∧
      WordsAt z.mem B.ids (kept.map fun i => (i.val : ℤ)) ∧
      List.ofFn (Edge.tableView z.mem B.dest (z.mem 22).toNat d) = TableRows.distinct xs ∧
      (∀ j ≤ k, ∀ u ∈ (execute P j s).support, Preserved B n d kept.length d s.mem u.mem) ∧
      k ≤ (n+1)*rate d w d ∧ (W.env L).width ≤ w*d+d+w+2*A+2 ∧
      z.time ≤ s.time + timeBound n d w d 0 A := by
  have small : Edge.RegionFits s.mem B.source (n*d) w :=
    fun j hj => PackRows.fits_iff.mpr (fit j hj)
  obtain ⟨z, k, path, pc, result, frame, bound, _⟩ :=
    distinctRows_placed lay ⟨args, fun _ _ => rfl⟩ small.rows sized.ge live code limit
  obtain ⟨words, charge⟩ := standard_cost lay sized L
  exact ⟨z, k, path, pc, result, result.rows.count, result.ids, result.view, frame, bound, words,
    path.charge.trans (Nat.add_le_add_left charge _)⟩

-- Executable texts, counts and bounds.
#print axioms PackRows.packRows
#print axioms StableLast.stableLast
#print axioms linkOps
#print axioms aliasOps
#print axioms initOps
#print axioms pickOps
#print axioms pointOps
#print axioms moveOps
#print axioms copyRow
#print axioms visit
#print axioms gather
#print axioms selectIDs
#print axioms distinctRows
#print axioms mappedRows
#print axioms program
#print axioms chosen
#print axioms gatherTicks
#print axioms ticks
#print axioms width
#print axioms width_eq
#print axioms mappedTicks
#print axioms timeBound

-- Physical execution, exact order, width and price.
#print axioms distinctRows_clean
#print axioms mappedRows_clean
#print axioms program_length
#print axioms mem_chosen
#print axioms chosen_order
#print axioms copyRow_exact
#print axioms gather_exact
#print axioms gather_run
#print axioms gather_accesses
#print axioms selectIDs_run
#print axioms Result.ids
#print axioms Result.read
#print axioms Result.lastID
#print axioms Result.increasing
#print axioms Result.view
#print axioms distinctRows_run_precise
#print axioms distinctRows_run
#print axioms distinctRows_from_memory
#print axioms distinctRows_list_run
#print axioms distinctRows_placed
#print axioms distinctRows_from_memory_placed
#print axioms pipeline
#print axioms mappedRows_run
#print axioms mappedRows_filter_run
#print axioms mappedRows_projection_run
#print axioms mappedRows_placed
#print axioms ticks_formula
#print axioms ticks_le
#print axioms standard_cost
#print axioms mapped_cost

-- Boundary and dirty-memory tests.
#print axioms empty_run
#print axioms constant_run
#print axioms zero_dim_run
#print axioms zero_width_run
#print axioms Boundary.empty_at_limit
#print axioms Boundary.sample_run
#print axioms Boundary.mapped_run

end CVPRelease.DistinctRows
