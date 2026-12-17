import ExactCVP.ReleaseGroupSlice
import ExactCVP.ReleaseGroupOrder
import ExactCVP.ReleaseLabelMaterial
import ExactCVP.ReleaseOtherRows
import ExactCVP.ReleaseGroupBuildFootprint
import ExactCVP.ReleaseGroupBuildLists
import ExactCVP.ReleaseGroupBuildTest

/-!
# Dense group construction after acceptance of ordered source IDs

`CVPRelease.GroupBuild.buildText` is a fixed 415-instruction returning text.
It runs ten allocation instructions, the 146 instructions of LabelMaterial,
the 76 of OtherRows, eleven sort setup instructions and the 172 of GroupOrder.
These are code sizes. The execution bound `ticks` includes the loop bodies,
tests and control transfers. All three components share the same memory.

## Entry

* 210, 211 and 212 hold m, n and the cleared matrix base.
* 217, 218 and 220 hold the base of Y, second target base and v.
* 221 through 224 hold r, the base of A, shift base and ordered ID base.
* 228 holds the first target base. 247 records u. 248 holds d.
* The m by n matrix, two m-word targets, u and v rows of n coefficients,
  n-word shift and r pairs of indices into A are the only input arrays.
  All are row-major with one signed integer per word. Read-only aliases
  are permitted. Bases exceed 256 and exclusive ends are at most d ≥ 258.
  No other cell has an entry-value requirement.

## Return

The program leaves all entry ports and original words intact. Starting at
d, the successive regions and their published base registers are as follows.

| Table | Words reserved | Register |
| --- | --- | --- |
| A[i] + A[j] + h | r*n | 225 |
| A[i] - A[j] | r*n | 226 |
| Packed parity labels | r | 227 |
| Corrected midpoint images | r*m | 229 |
| Difference images | r*m | 230 |
| Reusable other-list work row | n | 215 |
| Corrected other-list images | v*m | 219 |
| Stable sorted occurrence IDs | r | 201 |
| Home offsets | r | 207 |
| Slice ends | r | 208 |
| Chronological offset-length pairs | 2*r | 204 |

Register 22 contains the actual group count g. Register 249 contains
d + r*(2*n+2*m+6) + n + v*m. The last 2*(r-g) reserved words are protected
even at intermediate steps. The signed input width w only meters the run.
The local time bound is (r+v+1) times `polynomial m n w a`, where a is
the bit length of the largest of d, u, v and the code endpoint.

## Interfaces

* `contract` relates the exact path to the bounded Runs contract and the
  enclosing deterministic state. `Execution.inputs` gives every prefix.
* `from_memory` and `from_memory_run` derive every array and signed
  magnitude width directly from memory. `lists_placed` uses ordinary lists.
* `Built.handoff`, `Built.descriptor`, `Descriptor.at_rank`, `Built.cover`
  and `Built.total` describe the exact physical order, counts and provenance.
  `Result.flat` exposes the contiguous word encodings. `prepared_placed`
  specializes to canonical clearing for either target placement.
* The optional `build_then_slice` caller takes an extra index in 209.
  It uses seven paid instructions after the same build to allocate and
  request a group from GroupSlice, then runs the 101-instruction extraction.
  The basic build has no index requirement, including on an empty stream.
-/

namespace CVPRelease.GroupBuild

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (TableAt RowAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (Pairs)
open GroupSlice (packed records)
open TileRows (chosen)

variable {x : Sources} {u r v m n w : ℕ} {s z : Memory}
  {C : Twice.Cleared m n} {A : IntTable u n} {Y : IntTable v n}
  {h : Fin n → ℤ} {p : Pairs r u}

variable {P : Program} {t : State}

/-- Compositional entry with no supplied numerical bound or logical arrays.
Only the address ranges, raw scalar ports and validity of ID words are required. -/
theorem from_memory_run (b : Space x u r v m n) (d : Ports x u r v m n s)
    (valid : LabelMaterial.InRange s x.ids r u) :
    let A := Edge.tableView s x.rows u n
    let p := LabelMaterial.readIds s x.ids r u valid
    Runs (window x u r v m n (signedWidth s x u v m n)) buildText s (ticks r v m n)
      (writes x r v m n (groups A p))
      (Result x (cleared s x m n) A (Edge.tableView s x.other v n) (Edge.rowView s x.shift n) p s) :=
  run_local b (read_entry d valid) (read_bounds ..)

/-- One return and one actual step count for all claims. The same memory
contains all three producer results, every original payload, the exact
chosen-key schedule, the group count and the next-free word. -/
theorem contract (b : Space x u r v m n) (e : Entry x C A Y h p t.mem)
    (a : Bounds w C A Y h) (live : t.halted = false) (code : At P t.pc (program t.pc)) :
    let l := plan x r v m n
    let g := groups A p
    let F := writes x r v m n g
    let W := window x u r v m n w
    ∃ z k, Execution P t z k w x C A Y h p ∧
      run P k t = PMF.pure z ∧ z.pc = t.pc+415 ∧ z.halted = false ∧
      Runs W buildText t.mem (ticks r v m n) F
        (fun y => y = z.mem ∧ Result x C A Y h p t.mem y) ∧
      PrefixIn buildText t.mem k F ∧ SameOutside F t.mem z.mem ∧
      GroupOrder.Handoff l.sorted l.tab l.desc (records A p) (recordKey A p) z.mem ∧
      z.mem 22 = (g : ℤ) ∧ z.mem 249 = ((x.d + space r v m n : ℕ) : ℤ) ∧
      TableAt z.mem l.right.out (OtherRows.values C Y h) ∧
      F.card = 47 + occupied r v m n g ∧
      k ≤ (r+v+1) * rate m n ∧
      z.time ≤ t.time + (r+v+1) * polynomial m n w (inputBits x u v (t.pc+415)) ∧
      ∀ j ≤ k, ∀ y ∈ (run P j t).support, Entry x C A Y h p y.mem ∧
        Preserved x r v m n g t.mem y.mem := by
  obtain ⟨z, k, ex⟩ := build_placed b e a live code
  exact ⟨z, k, ex, ex.result, ex.pc, ex.live, ex.runs, ex.prefixIn, ex.path.frame,
    ex.output.handoff, ex.output.words.1, ex.output.free.1, ex.output.other.out, writes_card b _,
    ex.bound.trans (ticks_le ..), ex.price, ex.inputs⟩

-- The concrete texts, programs, allocation and price.
#print axioms rowOps
#print axioms LabelMaterial.materialText
#print axioms OtherRows.rowsText
#print axioms OtherRows.pipelineText
#print axioms orderOps
#print axioms GroupOrder.groupOrder
#print axioms buildText
#print axioms program
#print axioms plan
#print axioms window
#print axioms ticks
#print axioms timeBound
#print axioms sliceOps
#print axioms GroupSlice.groupSlice
#print axioms buildAndSlice
#print axioms combinedProgram

-- The physical machine contract and reusable handoff.
#print axioms build_clean
#print axioms build_size
#print axioms program_length
#print axioms build_run
#print axioms build_uniform
#print axioms build_path
#print axioms build_placed
#print axioms from_memory_run
#print axioms from_memory
#print axioms lists_placed
#print axioms prepared_placed
#print axioms contract
#print axioms chosen_eq
#print axioms Built.handoff
#print axioms Built.descriptor
#print axioms Descriptor.at_rank
#print axioms Descriptor.score
#print axioms Built.cover
#print axioms Built.total
#print axioms Built.matched
#print axioms Result.flat
#print axioms Result.free
#print axioms Execution.untouched
#print axioms writes_card
#print axioms reserve
#print axioms time_le
#print axioms build_then_slice
#print axioms build_then_slice_placed

-- Boundary and signed executions.
#print axioms no_pairs
#print axioms zero_bits
#print axioms Test.empty
#print axioms Test.empty_rows
#print axioms Test.signed
#print axioms Test.placed
#print axioms Test.signed_slice

end CVPRelease.GroupBuild
