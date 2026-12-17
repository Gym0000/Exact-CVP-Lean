import ExactCVP.ReleaseDedupPayload
import ExactCVP.ReleaseGroupSlice
import ExactCVP.ReleaseRecoverRows
import ExactCVP.ReleaseDualDedupCalls
import ExactCVP.ReleaseDualDedupPolynomial
import ExactCVP.ReleaseDualDedupIntegration

/-!
# Two independent chronological deduplications of one selected group

`dualDedup` is a fixed, returning 663-instruction text. Both calls use
`DedupPayload.autoDedup`. The first begins at PC + 13 and the second at
PC + 345. The only intervening instructions save the first result, select
the other input and allocate the second set of buffers.

## Calling convention

* On entry 22 holds the selected count r and 210 holds the dimension m.
  Registers 231, 232, 233 point to the signed midpoint rows, signed
  difference rows and shared two-word coefficient IDs. These five words
  are the actual return registers of GroupSlice. Register 234 holds F.
* The three read intervals start above 256 and end at or below F. They
  may overlap. There are no initialization requirements on either
  allocation or on any other register. The dimension can be zero.
* Each allocation at base b consists, in order, of r keys, r marks,
  r chronological source positions, r*m row words and 2*r ID words.
  The second base is F+5*r+r*m. Register 234 returns F+10*r+2*(r*m).
* On return W' uses 235 for its count, 236 for rows, 237 for IDs and
  238 for positions. Z' uses 22, 217, 221 and 216 in the same order.
  Registers 211 and 212 hold the original r and m. Rows and ID pairs
  have strides m and 2. The two returned counts are independent.
* The only low writes are within 20–29, 200–206, 210–221, 234–238
  and control 256. Every prefix preserves 120–199, all high words
  below F, the unused dense suffixes and the unallocated high suffix.

## Interfaces

* `runs`, `from_memory` and `contract` provide self-sizing execution.
  `Returned.calls` gives actual host states and exact tick decomposition.
  `ticks` is the count-sensitive cap. The actual tick witness k determines
  the execution, price, and prefix. `polynomial` uses only m, the three
  input widths and the bit size of the larger of F and the entry PC.
* `Dense.last`, `Dense.copied` and `Result.views` describe the final
  words. `Group.rectangle` identifies the two projections in Twice and
  both source maps in RecoverRows. `Group.ready` is the optional decoder
  bridge when the caller also has its header and other coefficient data.
* `provided` and `provided_output` construct the local `Provided`
  interface from GroupSlice.Delivered and GroupSlice.Output. The combined
  `pipeline` runs extraction and both passes in 764 instructions of text.
  `after_order_placed` is its placed theorem. `from_records` removes the
  externally named raw stream. `order_then_pipeline` also runs GroupOrder.
* `empty_run`, `zero_columns`, `Test.signed`, `Test.embedded` and
  `Integration.signed_run` exercise the same texts. A valid extracted group
  is nonempty. The standalone entry accepts an empty range as well.
-/

namespace CVPRelease.DualDedup

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Split (IntTable)
open DedupPayload (autoDedup dataWidth autoTicksFor autoRate)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Edge (TableAt FitsTable)

open Spec (Coeff)
open Twice (Pair Cleared keepRows selectPairs)
open DedupPayload (interpret group representatives)
variable {W : Window} {x y p F r m u n a k : ℕ} {s v z : Memory}
  {X Y : IntTable r m} {D : IntTable r 2}

variable {ids : Pairs r u} {A : IntTable u n} {C : Cleared m n} {h d : Coeff n}
  {g : Pair n → Fin m → ℤ} {ps : List (Pair n)}

variable {B : GroupSlice.Bases} {raw : List (Pair n)} {all : Pairs raw.length u}
  {j c b : ℕ} {P : Program} {t : State}

/-- One physical execution, its exact prefix and frame, both distinct counts,
typed payloads and the next free word. The analysis obtains all widths from
the three input arrays. No bit bound is supplied by the caller. -/
theorem contract (l : Layout x y p F r m) (args : Args x y p F r m t.mem)
    (mid : TableAt t.mem x X) (delta : TableAt t.mem y Y) (pairs : IdsAt t.mem p ids)
    (live : t.halted = false) (code : At P t.pc (program t.pc)) :
    let D := idTable ids
    let E := writes x y F X Y
    let W := window F X Y D
    ∃ z k, Returned x y p F X Y D P t z k ∧
      Runs W dualDedup t.mem k E (fun v => v = z.mem ∧ Result F X Y D v) ∧
      run P k t = PMF.pure z ∧ z.pc = t.pc+663 ∧ z.halted = false ∧
      PrefixIn dualDedup t.mem k E ∧ SameOutside E t.mem z.mem ∧
      (∀ j ≤ k, ∀ v ∈ (run P j t).support, Preserved F X Y t.mem v.mem) ∧
      Result F X Y D z.mem ∧ z.mem 234 = ((F+10*r+2*(r*m) : ℕ) : ℤ) ∧
      z.mem 235 = ((List.ofFn X).toFinset.card : ℤ) ∧
      z.mem 22 = ((List.ofFn Y).toFinset.card : ℤ) ∧
      IdsAt z.mem (z.mem 237).toNat (ids ∘ (kept X).get) ∧
      IdsAt z.mem (z.mem 221).toNat (ids ∘ (kept Y).get) ∧
      z.time ≤ t.time + (r+1)*polynomial m (dataWidth X) (dataWidth Y) (dataWidth D)
        (addressBits (max F t.pc)) := by
  obtain ⟨z, k, path, out⟩ := placed l
    ⟨args, mid, delta, DedupPayload.ids_table.mp pairs⟩ live code
  exact ⟨z, k, path, path.trace.path.runs ⟨rfl, out⟩, path.path, path.returnPC, path.live,
    path.prefixIn, path.frame, path.saved, out, by rw [out.next, finish_eq], out.cards.1,
    out.cards.2, out.typed.1, out.typed.2, path.polynomial_time l⟩

/-- Direct placed entry when the two tables are the images of one group.
Its coefficient interpretation may contain repeated pairs or repeated vectors. -/
theorem group_placed (l : Layout x y p F r m) (args : Args x y p F r m t.mem)
    (mid : TableAt t.mem x (mids C A h ids)) (delta : TableAt t.mem y (deltas C A ids))
    (pairs : IdsAt t.mem p ids)
    (live : t.halted = false) (code : At P t.pc (program t.pc)) :
    let X := mids C A h ids
    let Y := deltas C A ids
    ∃ z k, Returned x y p F X Y (idTable ids) P t z k ∧
      Group F C A h ids (group A ids) z.mem := by
  obtain ⟨z, k, path, out⟩ := placed l
    ⟨args, mid, delta, DedupPayload.ids_table.mp pairs⟩ live code
  exact ⟨z, k, path, out.groupResult rfl⟩

/-- A nonempty third list suffices to instantiate the selected rectangle.
Positivity of the other two lengths and compatibility for every cross-pair
come from the actual extraction. The four arrays are in the same memory. -/
theorem Extracted.rectangle (o : Extracted W B F j raw d C A h all s z)
    (ys : List (Coeff n)) (hy : 0 < ys.length) :
    let ps := selectPairs raw d
    let R := C.rectangle h ps ys (RecoverRows.keep_pos (C.midRow h) o.positive)
      (RecoverRows.keep_pos C.diffRow o.positive) hy
    let D := o.result.arrays
    R.Compatible ∧ TableAt z (z 236).toNat (R.wRows C h) ∧ TableAt z (z 217).toNat (R.zRows C) ∧
    RecoverRows.IDs z (z 237).toNat D.mid ∧ RecoverRows.IDs z (z 221).toNat D.diff ∧
    RecoverRows.Represents D R ∧ z 235 = ((keepRows (C.midRow h) ps).length : ℤ) ∧
    z 22 = ((keepRows C.diffRow ps).length : ℤ) := by
  exact ⟨C.rectangle_compatible h (d := d) (fun _ hm => (Twice.mem_selectPairs.mp hm).2)
    _ _ _, o.result.rectangle ys o.positive hy⟩

-- Machine texts and numerical cost functions.
#print axioms enterOps
#print axioms allocOps
#print axioms switchOps
#print axioms pass
#print axioms dualDedup
#print axioms program
#print axioms pipeline
#print axioms pipelineProgram
#print axioms ordered
#print axioms Test.host
#print axioms Integration.caller
#print axioms advance
#print axioms finish
#print axioms ticks
#print axioms pipelineTicks
#print axioms polynomial
#print axioms pipelinePolynomial

-- Machine certificates, order, and handoff.
#print axioms program_length
#print axioms pipeline_length
#print axioms pass_layout
#print axioms exact_run
#print axioms runs
#print axioms from_memory_placed
#print axioms Returned.calls
#print axioms Returned.polynomial_time
#print axioms contract
#print axioms Dense.last
#print axioms Result.cards
#print axioms Result.views
#print axioms Preserved.tails
#print axioms group_placed
#print axioms Projection.read
#print axioms Group.rectangle
#print axioms Group.ready
#print axioms provided
#print axioms provided_output
#print axioms delivered_placed
#print axioms after_order_placed
#print axioms PipelineReturn.polynomial_time
#print axioms from_records
#print axioms order_then_pipeline
#print axioms original_last
#print axioms Extracted.original
#print axioms Extracted.rectangle

-- Boundary and signed executions.
#print axioms empty_run
#print axioms zero_columns
#print axioms Test.independent
#print axioms Test.signed
#print axioms Test.embedded
#print axioms Integration.signed_run

end CVPRelease.DualDedup
