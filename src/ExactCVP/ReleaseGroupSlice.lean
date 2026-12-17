import ExactCVP.ReleaseGroupOrder
import ExactCVP.ReleaseLabelMaterial
import ExactCVP.ReleaseDistinctRows
import ExactCVP.ReleaseGroupSliceRecords
import ExactCVP.ReleaseGroupSliceIntegration

/-!
# Physical extraction of a single group before independent deduplication

`CVPRelease.GroupSlice.groupSlice` is a fixed 101-instruction returning text.
It uses the descriptor at group index j twice, loading the offset and the
positive count from consecutive cells. Three calls to `DistinctRows.gather`
read the same slice of resident raw IDs, in order. Every occurrence survives.

## Calling convention

* GroupOrder leaves the sorted ID base in 201 and the pair base in 204.
* LabelMaterial supplies m in 210, r in 221, the two-word source ID base
  in 224, and the midpoint and difference bases in 229 and 230.
* The caller supplies the zero-based group index in 209 and the three
  destinations in 231, 232 and 233. No initial scratch or output word is read.
* The selected length replaces the group count in 22. The relative start
  is in 216. The program restores 204 before returning. Other scratch cells
  are 20 through 27, 214 through 219 and structured control 256.
* Coordinate row strides are m and the ID stride is two. All bases exceed
  256 and exclusive ends fit the data window. Read-only inputs may alias.
  Output allocations are mutually disjoint and avoid all five input regions.

## Interfaces

* `extract_run` and `extract_placed` take the two producer results in a
  common memory and derive the raw list from its source coefficient IDs.
  `Output.views` recovers both lists and the filtered ID pairs at the
  length actually returned by the machine. `Output.fits` provides the two
  independent row-width bounds for subsequent calls.
* `handoff_exact` uses `GroupOrder.Handoff.physical` directly with an
  externally named raw list, a pointwise interpretation of the source IDs,
  and any sufficient destination capacity. `Delivered.at_rank` connects
  each physical raw ID, both payload IDs and both signed rows.
* `from_memory` uses only resident words, region bounds and validity.
  `contract` exposes the exact instruction log, prefix and frame.
* `order_then_slice` proves direct composition with the upstream producer.
  `Integration.signed_run` also includes LabelMaterial and paid caller setup.
  The standalone extraction neither sorts nor deduplicates.
-/

namespace CVPRelease.GroupSlice

open LinftySVP.Algorithm (Memory State Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open Split (IntTable)
open LabelMaterial (Pairs)
open Twice (selectPairs)
open TileRows (chosen)

variable {W : Window} {u r m n w j sorted desc tab stop b : ℕ}
  {s : Memory} {P : Program} {t : State} {lb : LabelMaterial.Bases} {o : Destinations}
  {A : IntTable u n} {h : Coeff n} {p : Pairs r u} {C : Twice.Cleared m n} {f : Fin r → ℕ}

/-- Exact extraction with no externally supplied raw list, key agreement,
slice offset, length, or ID order. The only group argument is the index. -/
theorem extract_exact (order : GroupOrder.Result lb.label sorted tab stop desc b f s)
    (mat : LabelMaterial.Result lb C A h p s) (req : Request o j s)
    (hj : j < (chosen (records A p)).length)
    (l : Layout W (connect lb sorted desc o) r (chosen (records A p)).length m r)
    (bd : LabelMaterial.Bounds w C A h) (wide : width u n w ≤ (W.env 0).width) :
    let B := connect lb sorted desc o
    let raw := records A p
    let d := (chosen raw)[j]'hj
    let k := (selectPairs raw d).length
    ∃ v, Edge.ExactRun W groupSlice s v (ticks k m) (writes B k m) ∧
      Output B j raw d C A h p s v := by
  have len := records_length A p
  generalize eq : records A p = raw at len hj l ⊢
  subst r
  have rep := represents_iff.mpr eq
  obtain ⟨v, path, done⟩ := handoff_exact hj (common_handoff mat order rep) mat rep
    order.slots.sorted.saved.args.dest order.dest req l
    ((positions_length ..).symm.trans_le (positions_le ..)) (material_fits bd wide)
  exact ⟨v, path.toExactRun, done.output rep⟩

/-- Standard compositional contract with the exact prefix budget.
The bit bound follows from the original LabelMaterial numerical bounds. -/
theorem extract_run (order : GroupOrder.Result lb.label sorted tab stop desc b f s)
    (mat : LabelMaterial.Result lb C A h p s) (req : Request o j s)
    (hj : j < (chosen (records A p)).length)
    (l : Layout W (connect lb sorted desc o) r (chosen (records A p)).length m r)
    (bd : LabelMaterial.Bounds w C A h) (wide : width u n w ≤ (W.env 0).width) :
    let B := connect lb sorted desc o
    let raw := records A p
    let d := (chosen raw)[j]'hj
    let k := (selectPairs raw d).length
    Runs W groupSlice s (ticks k m) (writes B k m) (Output B j raw d C A h p s) ∧
    PrefixIn groupSlice s (ticks k m) (writes B k m) := by
  obtain ⟨_, path, done⟩ := extract_exact order mat req hj l bd wide
  exact ⟨path.runs done, path.writes⟩

/-- Priced extraction in arbitrary enclosing code. The local price uses
only the maximum active data endpoint, the caller code endpoint and the
original payload bit bounds. The returned prefix frame covers all inputs. -/
theorem extract_placed (order : GroupOrder.Result lb.label sorted tab stop desc b f t.mem)
    (mat : LabelMaterial.Result lb C A h p t.mem) (req : Request o j t.mem)
    (hj : j < (chosen (records A p)).length)
    (l : Layout W (connect lb sorted desc o) r (chosen (records A p)).length m r)
    (bd : LabelMaterial.Bounds w C A h)
    (live : t.halted = false) (code : At P t.pc (program t.pc)) :
    let B := connect lb sorted desc o
    let raw := records A p
    let d := (chosen raw)[j]'hj
    let k := (selectPairs raw d).length
    let H := top B r (chosen raw).length m k
    ∃ z, Returned (meter H (width u n w)) (t.pc+101) B r (chosen raw).length m k P t z ∧
      Output B j raw d C A h p t.mem z.mem ∧
      z.time ≤ t.time + timeBound k m (width u n w) (max H (t.pc+101)).size := by
  have len := records_length A p
  generalize eq : records A p = raw at len hj l ⊢
  subst r
  have rep := represents_iff.mpr eq
  obtain ⟨z, ret, done, cost⟩ := after_order_priced hj order mat rep req l bd live code
  exact ⟨z, ret, done.output rep, cost⟩

-- Fixed programs, price functions and reference computations.
#print axioms indexOps
#print axioms readOps
#print axioms header
#print axioms bindOps
#print axioms DistinctRows.gather
#print axioms copy
#print axioms body
#print axioms restoreOps
#print axioms groupSlice
#print axioms program
#print axioms copyTicks
#print axioms bodyTicks
#print axioms ticks
#print axioms timeBound
#print axioms width
#print axioms top
#print axioms meter
#print axioms records
#print axioms positions
#print axioms selectedIDs
#print axioms encodeIDs
#print axioms Integration.caller

-- Machine contracts, price, footprint, provenance and integration.
#print axioms groupSlice_size
#print axioms groupSlice_clean
#print axioms ticks_eq
#print axioms time_le
#print axioms writes_card
#print axioms header_accesses
#print axioms stores
#print axioms groupSlice_exact
#print axioms groupSlice_run
#print axioms groupSlice_placed
#print axioms from_memory
#print axioms contract
#print axioms Result.read
#print axioms Preserved.tails
#print axioms common_handoff
#print axioms handoff_slice
#print axioms handoff_run
#print axioms handoff_exact
#print axioms Delivered.at_rank
#print axioms Recovered.readIDs
#print axioms after_order_run
#print axioms after_order_placed
#print axioms order_then_slice
#print axioms extract_exact
#print axioms extract_run
#print axioms extract_placed
#print axioms Output.views
#print axioms Output.fits

-- Boundary and dirty-memory executions.
#print axioms no_group_empty
#print axioms no_valid_empty
#print axioms zero_dim_run
#print axioms Boundary.singleton_run
#print axioms Boundary.alias_run
#print axioms Integration.signed_run

end CVPRelease.GroupSlice
