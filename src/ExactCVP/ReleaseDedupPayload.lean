import ExactCVP.ReleaseDistinctRows
import ExactCVP.ReleaseKeyOrder
import ExactCVP.ReleaseLabelMaterial
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleaseDedupPayloadGroupTest
import ExactCVP.ReleaseDedupPayloadPipeline
import ExactCVP.ReleaseDedupPayloadSlice

/-!
# Stable last-occurrence rows with original two-word payloads

The self-sizing entry is `autoDedup` (318 instructions). Its prefix scans
the signed cells for the largest magnitude, counts its bits by halving and
writes the least sufficient width to 213. The supplied-width entry
`dedupPayload` (281 instructions) starts directly at the packing stage.

## Calling convention

* 210, 211, 212 hold the row source, row count r and dimension m.
* 213 supplies the magnitude width only in the supplied-width call.
* 214, 215, 216 point at r-word key, mark and position buffers.
* 217 points at the dense row output of capacity r*m.
* 220 and 221 point at the original and dense pair arrays of capacity 2*r.

All bases exceed 256. The two inputs can overlap. The buffers and outputs
are disjoint from the inputs and one another. `adjacent_layout` provides a
concrete allocation. Scratch, output and position cells may start dirty.

On return 22 holds the count, 216 still addresses the increasing stream of
original positions and 217 has been restored. The two outputs have strides
m and 2 and share that count. The second pass uses the position stream
directly. A single call to DistinctRows performs selection.

## Interfaces

* `contract` combines the self-sizing physical call, last source witness,
  both dense outputs and explicit charge. `chosen_eq_measured` identifies
  the position lists for the two entries.
* `auto_from_memory` and `from_memory` take physical descriptors and arrays.
  `auto_run_precise` and `dedupPayload_run_precise` give count-sensitive
  budgets and write sets. `Result.read` and `Result.last` identify the exact
  representative in each output slot. `Result.copied` relates both outputs
  to the actual entry memory.
* `auto_from_memory_placed` and `from_memory_placed` give arbitrary placement,
  prefix frames, deterministic return and bit-time bounds. `auto_group_placed`
  specializes the standard window to address-sized ID pairs.
* `auto_W'_run` and `auto_Z'_run` consume the two kinds of resident slices
  independently. `GroupResult.read` and `GroupResult.decode` interpret raw IDs
  in the original coefficient table. `rectangle` connects both outputs to
  the reference tables. `group_key_slice` identifies the input order of a
  slice given by the key-order position stream. `slice_run` and
  `GroupResult.original_last` lift the conclusion to that original stream.
* `pipeline` witnesses both gathers in one caller execution and describes
  every indirect load and store from the first gather through return.
-/

namespace CVPRelease.DedupPayload

open LinftySVP.Algorithm (Memory Program State addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open DistinctRows (Bases chosen Materialized)
open LabelMaterial (Pairs IdsAt idTable)

variable {B : Bases} {src dst H L r m w u : ℕ} {X : IntTable r m}
    {ids : Pairs r u} {s z : Memory}

/-- A larger valid supplied width and the least measured width produce
the very same position list, including when two payloads are equal. -/
theorem chosen_eq_measured (fit : Edge.FitsTable w X) :
    chosen w X = chosen (dataWidth X) X := by
  apply (StableLast.lastIDs_strict _).eq_of_mem_iff (StableLast.lastIDs_strict _)
  intro i
  exact (DistinctRows.mem_chosen fit i).trans
    (DistinctRows.mem_chosen (dataWidth_fits X) i).symm

/-- The physical two-word table in output order, with no projection
hypothesis tying the ID words to the row values. -/
theorem Result.keptIDs (res : Result s B src dst w X (idTable ids) z) :
    IdsAt z dst ((chosen w X).map ids).get := by
  apply ids_materialized
  rw [List.map_map]
  exact res.pairs

/-- Allow arbitrary ID width in the price certificate. Only the actual
ID words contribute, even if their type admits a much larger range. -/
def dataWindow (H : ℕ) (X : IntTable r m) (Y : IntTable r 2) : Window :=
  ⟨258, H, max (DistinctRows.width r m (dataWidth X)) (dataWidth Y), by decide⟩

/-- Full self-sizing contract for typed source positions. The only memory
preconditions are a physical descriptor and its two input tables. The window
is used to bound charges and is absent from the executable program. -/
theorem contract {P : Program} {t : State}
    (lay : Layout (dataWindow H X (idTable ids)) B src dst r m)
    (args : AutoArgs t.mem B src dst r m)
    (rows : Edge.TableAt t.mem B.source X) (pairs : IdsAt t.mem src ids)
    (live : t.halted = false) (code : At P t.pc (autoProgram t.pc)) (limit : t.pc+318 ≤ L) :
    let W := dataWindow H X (idTable ids)
    let w := dataWidth X
    let b := dataWidth (idTable ids)
    let ys := chosen w X
    let E := autoWrites B dst r m ys.length
    ∃ y k, DistinctRows.Placed W L autoDedup P t y k (autoTicksFor r m w ys.length) E ∧
      y.pc = t.pc+318 ∧ PrefixIn autoDedup t.mem k E ∧ SameOutside E t.mem y.mem ∧
      (∀ j ≤ k, ∀ v ∈ (run P j t).support, Preserved B src dst r m ys.length t.mem v.mem) ∧
      Result t.mem B src dst w X (idTable ids) y.mem ∧
      y.mem 213 = (w : ℤ) ∧ y.mem 22 = (ys.length : ℤ) ∧
      Materialized y.mem B.dest (TableRows.distinct (List.ofFn X)) ∧
      IdsAt y.mem dst (ys.map ids).get ∧
      (∀ a : Fin r, ∃! j : Fin ys.length,
        let i := ys.get j
        X i = X a ∧ y.mem (B.ids+j.val) = (i.val : ℤ) ∧ (∀ c, X c = X a → c ≤ i) ∧
        (∀ c : Fin m, y.mem (B.dest+j.val*m+c.val) = X a c) ∧
        y.mem (dst+j.val*2) = ((ids i).1.val : ℤ) ∧
        y.mem (dst+j.val*2+1) = ((ids i).2.val : ℤ)) ∧
      k ≤ (r+1)*autoRate m w ∧
      y.time ≤ t.time + bitCost r m w b (addressBits (max H L)) (autoRate m w) := by
  let W := dataWindow H X (idTable ids)
  have sized : W.width = max (DistinctRows.width r m (dataWidth X)) (dataWidth (idTable ids)) :=
    rfl
  have wide : dataWidth (idTable ids) ≤ (W.env 0).width := by
    have h : dataWidth (idTable ids) ≤ W.width := le_max_right ..
    simp only [Window.env]
    omega
  obtain ⟨y, k, path, pc, exponent, post, frame, bound, _⟩ := auto_placed lay
    ⟨args, rows, ids_table.mp pairs⟩ (le_max_left ..) (dataWidth_le_iff.mp wide)
    live code limit
  have dense := post.rows
  rw [DistinctRows.chosen_order post.fit] at dense
  exact ⟨y, k, path, pc, path.prefixIn, path.frame, frame, post, exponent, post.count,
    dense, post.keptIDs, post.last, bound,
    path.time.trans (Nat.add_le_add_left (charge_le lay sized.le bound L) _)⟩

#print axioms dataWindow
#print axioms chosen_eq_measured
#print axioms Result.keptIDs
#print axioms contract
#print axioms pipeline
#print axioms second_exact
#print axioms slice_run
#print axioms GroupResult.original_last

-- Executable texts, placement and charges.
#print axioms dedupPayload
#print axioms program
#print axioms autoDedup
#print axioms autoProgram
#print axioms dataWidth
#print axioms ticksFor
#print axioms autoTicksFor
#print axioms bitCost
#print axioms auto_clean
#print axioms clean
#print axioms autoProgram_length
#print axioms program_length
#print axioms dataWidth_le_iff
#print axioms scan_exact
#print axioms width_run
#print axioms second_run
#print axioms dedupPayload_run_precise
#print axioms dedupPayload_run
#print axioms auto_run_precise
#print axioms auto_run
#print axioms from_memory
#print axioms auto_from_memory
#print axioms dedupPayload_placed
#print axioms auto_placed
#print axioms from_memory_placed
#print axioms auto_from_memory_placed
#print axioms ticks_formula
#print axioms autoTicks_formula
#print axioms autoTicks_le

-- Ordered provenance and group specializations.
#print axioms Result.increasing
#print axioms Result.copied
#print axioms Result.last
#print axioms Result.views
#print axioms Result.projection
#print axioms group_key_slice
#print axioms GroupResult.read
#print axioms W'_run
#print axioms Z'_run
#print axioms auto_W'_run
#print axioms auto_Z'_run
#print axioms auto_group_placed
#print axioms rectangle
#print axioms compatible

-- Boundary executions.
#print axioms empty_at_limit
#print axioms zero_dim_run
#print axioms zero_width_run
#print axioms Test.signed
#print axioms Test.independent
#print axioms Test.mid_run
#print axioms Test.diff_run

end CVPRelease.DedupPayload
