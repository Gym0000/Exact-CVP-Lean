import ExactCVP.ReleaseDualDedup
import ExactCVP.ReleaseGroupBuild
import ExactCVP.ReleaseOnlineKeys
import ExactCVP.ReleaseGroupLoadUniform
import ExactCVP.ReleaseGroupLoadBoundary
import ExactCVP.ReleaseGroupLoadTest

/-!
# Loading a chronological dense group from persistent memory

`CVPRelease.GroupLoad.groupLoad` is a returning 779-instruction text. Its
first 15 instructions copy the bank and compute three destinations and the
next allocation address. The remaining 764 instructions are the existing
`DualDedup.pipeline`. Neither the loader nor the calls need an initially
empty workspace.

## Persistent inputs

| Register | Meaning |
| --- | --- |
| 165 | Row dimension m |
| 166 | Number r of raw occurrences |
| 167 | Sorted original position stream |
| 168 | Chronological offset-length descriptors |
| 169 | Original two-word coefficient ID pairs |
| 170 | Original signed midpoint images |
| 171 | Original signed difference images |
| 172 | Zero-based index j in chosen raw |
| 173 | Reusable first free address F |

`Entry` combines this bank with `High`. The five input regions lie above
256 and end at or before F. They may alias if their values agree. `Routed`
describes the exact sorted subarray for each descriptor. `from_arrays`
derives it from the two flat output arrays of GroupOrder. `from_memory`
reads the semantic IDs from the actual pair words. No visited status,
old register value, or selected length is required.

## Return

For the selected length l, the temporary tables begin at F, F+r*m and
F+2*r*m. Register 234 enters the pipeline at F+2*r*m+2*r and returns
F+2*r*m+2*r+10*l+2*l*m. Every address from this return value onward
retains its entry value, even at intermediate prefixes.

| Projection | Count | Signed rows | Two-word IDs | Relative positions |
| --- | --- | --- | --- | --- |
| Midpoint | 235 | 236 | 237 | 238 |
| Difference | 22 | 217 | 221 | 216 |

`Handoff` and `Side.last` give the physical values and two independent
strictly increasing maps to the greatest matching raw positions.
`Visit.rectangle` gives the signed decoder interface. `Returned.pipeline`
exposes the exact host state and program at the PC + 15 cut.

## Reuse and price

* `contract` prices the actual returning execution at any placement.
  The fee uses only m and input bit widths. `Returned.input_cost`
  specializes it to the original producer bounds. `uniform_runs` and
  `common_total` use a single window for the entire chosen schedule.
* `build_then_save` initializes the bank with nine paid instructions
  immediately after GroupBuild, including when there are no groups.
  `from_build_later` permits arbitrary subsequent scratch changes.
* `Returned.reenter` accepts a caller-selected new index. `two_placed`
  pays for the increment between adjacent visits. `build_two_placed`
  also runs the producer. `Test.signed` checks that whole path at PC 2.
-/

namespace CVPRelease.GroupLoad

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable)
open Split (IntTable)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Spec (Coeff)
open Twice (Pair Cleared keepRows selectPairs)
open TileRows (chosen)
open DualDedup (Before sliceIDs sourceWidth pipelineWindow pipelineWrites pipelineTicks finish advance)
open DedupPayload (dataWidth)

variable {W : Window} {b : Bases} {r g m n u j k i a : ℕ} {s v z : Memory}
  {raw : List (Pair n)} {p : Pairs raw.length u} {A : IntTable u n}
  {C : Cleared m n} {h d : Coeff n} {P : Program} {t q : State}

/-- One witness for the local execution, host execution, clock, all prefixes,
physical projections and reusable entry. Only the bank, high data, valid
index and live placement are hypotheses. -/
theorem contract (a : Entry b j raw C A h p t.mem) (hj : j < (chosen raw).length)
    (live : t.halted = false) (code : At P t.pc (program t.pc)) :
    let d := (chosen raw)[j]
    let ps := selectPairs raw d
    let ids := sliceIDs raw d p
    let X := mids C A h ids
    let Y := deltas C A ids
    let W := window b raw d C A h p
    let E := writes b raw.length X Y
    ∃ q k, Returned b j raw d C A h p P t q k ∧
      Runs W groupLoad t.mem k E (fun z => z = q.mem ∧ Handoff b j raw d C h p z ∧
        Entry b j raw C A h p z) ∧
      run P k t = PMF.pure q ∧ q.pc = t.pc+779 ∧ q.halted = false ∧
      PrefixIn groupLoad t.mem k E ∧ SameOutside E t.mem q.mem ∧
      Handoff b j raw d C h p q.mem ∧ Entry b j raw C A h p q.mem ∧
      q.mem 235 = ((keepRows (C.midRow h) ps).length : ℤ) ∧
      q.mem 22 = ((keepRows C.diffRow ps).length : ℤ) ∧
      TableAt q.mem (q.mem 236).toNat (C.midRow h ∘ (keepRows (C.midRow h) ps).get) ∧
      TableAt q.mem (q.mem 217).toNat (C.diffRow ∘ (keepRows C.diffRow ps).get) ∧
      IdsAt q.mem (q.mem 237).toNat (ids ∘ (DualDedup.kept X).get) ∧
      IdsAt q.mem (q.mem 221).toNat (ids ∘ (DualDedup.kept Y).get) ∧
      q.mem 234 = (b.next raw.length ps.length m : ℤ) ∧
      (∀ i ≤ k, ∀ y ∈ (run P i t).support,
        Bank b raw.length m j y.mem ∧ High b raw C A h p y.mem ∧
        (∀ x, 256 < x → x < b.F → y.mem x = t.mem x) ∧
        (∀ x, (q.mem 234).toNat ≤ x → y.mem x = t.mem x)) ∧
      k ≤ (ps.length+1)*rate m (sourceWidth C A h p) ∧
      q.time ≤ t.time + (ps.length+1)*polynomial m (sourceWidth C A h p)
        (addressBits (max b.F t.pc)) := by
  obtain ⟨q, k, ret⟩ := placed a hj live code
  have out := ret.visit.handoff
  have phys := ret.visit.group.physical
  refine ⟨q, k, ret, ret.visit.path.runs ⟨rfl, out, ret.visit.entry⟩,
    ret.path, ret.returnPC, ret.live, ret.prefixIn, ret.frame, out, ret.visit.entry,
    out.mid.size, out.delta.size, out.mid.data, out.delta.data, phys.typed.1, phys.typed.2,
    out.next, ?_, ret.visit.linear, ret.priced⟩
  intro i hi y hy
  obtain ⟨saved, entry⟩ := ret.saved i hi y hy
  refine ⟨entry.bank, entry.high, saved.prior, ?_⟩
  rw [phys.next, Int.toNat_natCast]
  exact saved.future

-- Executable texts and placements.
#print axioms loadOps
#print axioms groupLoad
#print axioms program
#print axioms saveOps
#print axioms buildInit
#print axioms initProgram
#print axioms stepOps
#print axioms twoVisits
#print axioms twoProgram
#print axioms buildTwo
#print axioms combinedProgram
#print axioms Test.host
#print axioms clean
#print axioms size
#print axioms program_length
#print axioms init_clean
#print axioms init_size
#print axioms init_length
#print axioms two_clean
#print axioms two_size
#print axioms combined_clean
#print axioms combined_size
#print axioms combined_length

-- Addresses, word arrays and the reusable invariant.
#print axioms Space.high
#print axioms Space.work_le
#print axioms Space.layout
#print axioms Space.dual
#print axioms Space.source
#print axioms loadRegs_range
#print axioms Bank.keep
#print axioms load_safe
#print axioms load_writes
#print axioms load_exact
#print axioms of_handoff
#print axioms High.transport
#print axioms High.keep
#print axioms High.reenter
#print axioms Entry.changeIndex
#print axioms Entry.keep
#print axioms next_eq
#print axioms preserved
#print axioms Preserved.gaps
#print axioms descriptor_at
#print axioms sorted_slice
#print axioms routed_of_words
#print axioms Arrays.of_built
#print axioms Arrays.high_for
#print axioms Arrays.high
#print axioms Arrays.entry
#print axioms before_words
#print axioms Arrays.keep

-- Execution, semantic outputs, and price.
#print axioms exact_in
#print axioms exact_run
#print axioms runs
#print axioms placed
#print axioms contract
#print axioms Visit.saved
#print axioms Visit.linear
#print axioms side_of_projection
#print axioms Visit.handoff
#print axioms Visit.frontier
#print axioms Visit.rectangle
#print axioms lookup
#print axioms Returned.pipeline
#print axioms Returned.reenter
#print axioms from_arrays
#print axioms from_memory
#print axioms selected_width
#print axioms ticks_le
#print axioms Space.address_le
#print axioms charge_le
#print axioms fee_mono
#print axioms visit_price
#print axioms total_price
#print axioms Returned.cost
#print axioms width_le
#print axioms polynomial_mono
#print axioms Returned.input_cost
#print axioms next_mono
#print axioms common_width
#print axioms uniform_exact
#print axioms uniform_runs
#print axioms common_price
#print axioms common_total

-- Producer, repeated visits, and boundary executions.
#print axioms build_space
#print axioms from_built_for
#print axioms from_built
#print axioms from_build
#print axioms from_build_later
#print axioms save_exact
#print axioms build_then_save
#print axioms init_placed
#print axioms step_exact
#print axioms two_placed
#print axioms Consecutive.price
#print axioms build_two_placed
#print axioms empty_init
#print axioms zero_rows
#print axioms Test.oneGroup
#print axioms Test.installed
#print axioms Test.zero_dim
#print axioms Test.selected
#print axioms Test.ranks_one
#print axioms Test.ranks_zero
#print axioms Test.read_first
#print axioms Test.read_second
#print axioms Test.embedded
#print axioms Test.many
#print axioms Test.keys
#print axioms Test.sentinel
#print axioms Test.signed

end CVPRelease.GroupLoad
