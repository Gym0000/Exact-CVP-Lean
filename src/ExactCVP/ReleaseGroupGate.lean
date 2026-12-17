import ExactCVP.ReleaseBucketJoint
import ExactCVP.ReleaseGroupBuild
import ExactCVP.ReleaseBudgetGate
import ExactCVP.ReleaseDenseCoeffProgram
import ExactCVP.ReleaseGroupGateInterface
import ExactCVP.ReleaseGroupGateSigned

/-!
# From a paid bucket join to the first dense gate and group construction

The fixed returning program `program` starts at a BucketJoint exit.
`jointProgram` includes the draw, parity, and bucket worker as well.
The optional `sliceProgram` and `restoreProgram` are separate callers.

## Entry and return

Use `Input.of_words` for contiguous signed inputs. The first list has
positive length. The six original regions can alias and must end at or
below p. Their bases exceed 256, with the first list starting at or above
258 as required by BucketJoint. The free suffix, scratch, PC location
and machine counters need no initialization. Rank, target dimension,
second length, and pair count may be zero.

| Registers | Meaning |
| --- | --- |
| 100–104 | u, n, Q = Meter.limit c n, first list base, p |
| 120–125 | m, n, u, v, c.h, c.q |
| 126–131 | matrix, first target, second target, first list, other list, shift |
| 213–215 on entry to the suffix | ID base, full K, emission bit |
| 250–251 on return | first pass bit, signed Q − (u + v + K) |
| 252–254 on return | saved K, ID base, emission bit |
| 255 on return | reject bit, one on timeout and zero when built |

The suffix reuses the exact quota in 102 and BudgetGate's signed
nonpositive test. It needs no divisibility or schedule side conditions.
At offset 13 a positive pass word jumps to the adapter at 17. Otherwise
the store and transfer at 14–16 skip all allocation and construction.
The placed builder starts at 32. The suffix resumes at 447, or 770
relative to the original worker entry.

## Proof interfaces

* `suffix` accepts the real paid return and resident data there.
  `after_paid` starts with the six original regions at the pre-draw entry.
  `Execution.call` and `Execution.jump` exhibit the actual state cuts.
  `Execution.rejected` bounds all effective addresses by 256.
* `Output.raw`, `Output.published`, `Output.handoff`, `Output.slice` and
  `Output.descriptor` expose the stable occurrence stream, count, signed
  tables and sorted slices. Registers 221 and 224 carry K and the ID base
  on success. Register 248 starts allocation immediately after the IDs.
  Register 249 skips the entire capacity of the group descriptors.
* `Outcome.ports` describes reused worker ports. In particular 209 is
  still the left key pointer. `Outcome.extract` accepts an optional index
  in persistent register 132, parks the group count and three pointers
  at 133–136, and executes one GroupSlice through the actual adapter.
  `restore_placed` reinstalls BudgetGate.Request.Ready after the caller
  is done with group ports, leaving 206 available for the count pointer.
* `contract` gives the joint law, charged segment and per-exit certificates.
  `Chain.prefix_frame` and `Chain.writes_on` stop at the actual return.
  `Data.jointCharge` is (Q + u + v + 1) times `Data.polynomial` in m, n
  and binary widths. All time claims use the RAM's actual clock.
* `Output.continue_dense` applies to any monad and interpreter.
  `Joint.runWith` couples the uniform-tape reference to the same exits.
  The first pass authorizes grouping only. The caller still has to
  measure the aggregate task count and apply the second gate.
-/

namespace CVPRelease.GroupGate

open LinftySVP.Algorithm (State Program run)
open LinftySVP.Algorithm.Structured
open RSA.RAM.Lib (PrefixIn)
open TileRows (hashPairs)

variable {m n : ℕ} {D : Data m n} {a : D.Draw} {P : Program} {s z : State} {k : ℕ}

/-- Trace the reported flag back to the physical join header and follow
both phases on the same program. No caller instructions execute between
the two reported states. -/
theorem Outcome.cuts (o : Outcome D P s a z k) :
    ∃ y i j, k = i+j ∧ D.Paid P s a y i ∧ y.pc = s.pc+323 ∧
      y.mem 213 = (D.base : ℤ) ∧ y.mem 214 = (D.K a : ℤ) ∧
      y.mem 215 = (if D.K a ≤ D.Q then 1 else 0) ∧
      Execution D a (D.width s.mem) P y z j ∧ run P j y = PMF.pure z ∧
      PrefixIn code y.mem j (writes D a) ∧ SameOutside (writes D a) y.mem z.mem ∧
      (z.mem 255 = 1 → BudgetGate.AccessBelow P y j 257) ∧
      (z.mem 255 = 0 → y.mem 215 = 1 ∧ z.mem 248 = (BucketJoint.next y.mem : ℤ) ∧
        z.mem 221 = y.mem 214 ∧ z.mem 224 = y.mem 213) := by
  obtain ⟨y,i,j,eq,d,x⟩ := o.via
  refine ⟨y,i,j,eq,d,d.pc,d.output.result.answer.1,d.output.result.count,d.output.result.flag,
    x,x.result,x.prefixIn,x.path.exactRun.frame,fun bad => (x.reject_word bad).2.1,?_⟩
  intro yes
  obtain ⟨emitted,free⟩ := (o.output.agrees d).2.2.2.2 yes
  have ok := o.output.decision.1.mp yes
  have p := (o.output.input ok).ports
  exact ⟨emitted,free,p.count.trans ((congrArg Nat.cast (D.size a ok)).trans
    d.output.result.count.symm),p.ids.trans d.output.result.answer.1.symm⟩

/-- Full arbitrary-placement contract. The segment uses variable exit
ticks, so a continuation receives its own unused fuel on each draw. -/
theorem contract (h : Input D s.mem) (live : s.halted = false)
    (place : At P s.pc (jointProgram s.pc)) :
    ∃ μ : PMF (Flow.Exit D.Draw), Joint D P s μ ∧ Flow.Segment P s D.jointFuel μ ∧
      μ.map Flow.Exit.value = Truncate.uniform D.Draw ∧
      μ.map (fun x => observe D.u n x.state) = (Truncate.uniform D.Draw).map (reference D) ∧
      ∀ x ∈ μ.support,
        let z := x.state
        let a := x.value
        Outcome D P s a z x.ticks ∧ z.pc = s.pc+770 ∧ z.halted = false ∧
        z.time ≤ s.time + (D.Q + D.u + D.v + 1) * D.polynomial s.mem P.length ∧
        SameOutside (jointWrites D a) s.mem z.mem ∧
        Pending D a z.mem ∧
        (z.mem 255 = 1 ↔ D.Q < D.u + D.v + (hashPairs a D.xs).length) ∧
        (z.mem 255 = 0 → D.Built a z.mem ∧
          GroupSlice.records D.xs.get (D.ids a) = hashPairs a D.xs ∧
          readRaw n z.mem = hashPairs a D.xs ∧
          z.mem 22 = ((TileRows.chosen (hashPairs a D.xs)).length : ℤ) ∧
          z.mem 249 = (D.next a : ℤ)) := by
  obtain ⟨μ,c⟩ := joint h live place
  refine ⟨μ,c,c.segment,c.uniform,c.graph,?_⟩
  intro x hx
  have d := c.supported x hx
  refine ⟨d,d.pc,d.live,d.time,d.frame.outside,d.pending,d.output.decision.2.1,?_⟩
  intro yes
  have ok := d.output.decision.1.mp yes
  exact ⟨d.output.built ok,D.raw x.value ok,d.output.raw ok,(d.output.handoff ok).count,
    by rw [Data.next,ite_eq_left ok]; exact (d.output.built ok).next⟩

-- The closed machine texts and their relocation functions.
#print axioms measureOps
#print axioms BudgetGate.nonposBit
#print axioms guardText
#print axioms setupOps
#print axioms GroupBuild.buildText
#print axioms acceptedText
#print axioms branch
#print axioms code
#print axioms program
#print axioms BucketJoint.code
#print axioms afterDraw
#print axioms jointText
#print axioms jointProgram
#print axioms requestOps
#print axioms sliceText
#print axioms sliceProgram
#print axioms restoreOps
#print axioms restoreText
#print axioms restoreProgram

-- The machine path, access bounds, frame, charge and interpretation.
#print axioms clean
#print axioms program_eq
#print axioms joint_eq
#print axioms joint_split
#print axioms Input.of_words
#print axioms entry_of_paid
#print axioms guard_run
#print axioms setup_exact
#print axioms accepted_run
#print axioms paid_run
#print axioms placed
#print axioms suffix
#print axioms after_paid
#print axioms Execution.jump
#print axioms Execution.call
#print axioms Execution.rejected
#print axioms Output.raw
#print axioms Output.handoff
#print axioms Output.published
#print axioms Output.slice
#print axioms Output.descriptor
#print axioms Output.rejected_none
#print axioms Output.continue_dense
#print axioms Output.hash_gate
#print axioms Outcome.ports
#print axioms Outcome.space
#print axioms Outcome.cuts
#print axioms Outcome.extract
#print axioms Extracted.pending
#print axioms restore_placed
#print axioms Layout.time_le
#print axioms Data.charge_bound
#print axioms prefixIn
#print axioms Chain.after_draw
#print axioms Chain.writes_on
#print axioms Chain.prefix_frame
#print axioms Chain.resume
#print axioms joint
#print axioms Joint.graph
#print axioms Joint.tape_law
#print axioms Joint.runWith
#print axioms contract

-- Boundary checks on concrete placements, including arbitrary old memory.
#print axioms Test.equality
#print axioms Test.over_by_one
#print axioms Test.overflow
#print axioms Test.saturated_dirty
#print axioms Test.zero_and_repeated
#print axioms Test.signed_slice

end CVPRelease.GroupGate
