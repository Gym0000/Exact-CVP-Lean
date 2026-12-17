import ExactCVP.ReleaseGroupGate
import ExactCVP.ReleaseOnlineKeys
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseJoinEnvelopeSuccess

/-!
# Original-input bounds for the first 770 instructions of dense traversal

* `contract` applies at any placement to the original GroupGate program.
  Both numerical list lengths enter the factor, even if either exceeds
  the quota. Only their bit lengths enter the quartic unit.
* `width_iff` and `widths` convert pointwise signed input bounds into
  bounds on the actual memory maximum and the worker's parity maximum.
  `uniform_inputs` accepts separate rate-zero bounds on all size fields.
* `next_le` bounds the additive allocation without using a word bound.
  `next_bits` bounds the binary return pointer even on oversized inputs.
  `high_write` confines actual high writes before the return.
  `Exit` gives the actual time, the caller frame, conditional cleanliness,
  both rejection cases and the value of word 249 on success.
  `Contract.trace` gives prefix protection and the deterministic Runs
  certificate after the tape has been drawn.
* `fixed` accepts arbitrary numerical list caps of rate at most
  `1 - gamma c`. `warm` derives the caps and all signed bounds for
  either orientation on the warm branch of the original driver.
* `cumulative` works for arbitrary batches within the exact trial count.
  `original` recovers the chronology and requests from a supported driver
  result. `History.price` works for every such history. Both the charge
  and allocation sums have rate `1 - gamma c + beta c`.
  The caller supplies matching placed entries and accounts for external
  allocations. No clean workspace is needed to invoke the program.

The sums include only these join segments. The semantic continuation
identifies possible replies without charging or executing the later gates,
tile work, solver calls or intervening host code.
-/

namespace CVPRelease.JoinEnvelope

open CVP.Parameters (Cost HasRate)
open LinftySVP.Algorithm (Program State)
open LinftySVP.Algorithm.Structured (At SameOutside)
open GroupGate (Data Input jointProgram jointWrites)

section Pointer

open ScalarBounds (size_add size_mul)

variable {m n b len i j : ℕ} {D : Data m n} {a : D.Draw}

/-- The upper end of the entire reserved interval has small binary width.
The quota estimate holds even for schedules outside the warm regime. -/
theorem ceiling_bits (d : Sizes D len b) :
    (D.p + D.factor * reserve m n).size ≤ 2*b + 19 := by
  have q : D.Q.size ≤ b + 10 := (limit_bits D.c n).trans (Nat.add_le_add_right d.rank _)
  have u : D.u.size ≤ b + 10 := d.left.trans (Nat.le_add_right ..)
  have v : D.v.size ≤ b + 11 := d.right.trans (Nat.le_add_right ..)
  have one : (1 : ℕ).size ≤ b + 12 := (by decide : (1 : ℕ).size ≤ 12).trans (Nat.le_add_left ..)
  have count : D.factor.size ≤ b + 13 := size_add (size_add (size_add q u) v) one
  have twice (x : ℕ) (h : x ≤ b) : (2*x).size ≤ b + 2 := by
    rw [Nat.mul_comm]
    exact size_mul ((Nat.size_le.mpr Nat.lt_two_pow_self).trans h) (by decide)
  have nine : (9 : ℕ).size ≤ b + 4 := (by decide : (9 : ℕ).size ≤ 4).trans (Nat.le_add_left ..)
  have extra : (reserve m n).size ≤ b + 5 :=
    size_add (Nat.le_succ_of_le (size_add (twice n d.rank) (twice m d.rows))) nine
  have space : (D.factor * reserve m n).size ≤ 2*b + 18 := (size_mul count extra).trans (by omega)
  exact size_add (d.pointer.trans (by omega)) space

theorem next_bits (pos : 0 < D.u) (d : Sizes D len b) (a : D.Draw) :
    (D.next a).size ≤ 2*b + 19 :=
  (Nat.size_le_size (next_le pos a)).trans (ceiling_bits d)

theorem next_bits_rate {B : Cost} (hb : HasRate B 0) :
    HasRate (fun N L => 2 * B N L + 19) 0 :=
  (LinkRate.scale_rate 2 hb).add (LinkRate.const_rate 19)

/-- The physical write set excludes the old high bank, the sentinel and
the suffix starting at the draw-specific free pointer. -/
theorem write_interval (high : 256 < j) (hit : j ∈ jointWrites D a) :
    D.p ≤ j ∧ j ≠ D.base - 1 ∧ j < D.next a := by
  have bot := D.past
  have mid : D.base ≤ (D.src a).d := Nat.le_add_right ..
  have top := GroupGate.after_ids D a
  rcases Finset.mem_union.mp hit with worker | gate
  · have loc := BucketJoint.write_cases worker
    change _ ∨ _ ∨ _ ∨ _ ∨ (D.p ≤ j ∧ j < D.base - 1) ∨
      (D.base ≤ j ∧ j < (D.src a).d) at loc
    omega
  · rcases GroupGate.write_cases gate with low | ⟨pass,loc⟩
    · omega
    · have endpt := GroupGate.end_bound D a
      rw [Data.next,ite_eq_left pass]
      omega

theorem high_write {P : Program} {s y : State} {start mid finish : D.Draw → State}
    {duration extra : D.Draw → ℕ}
    (path : GroupGate.Chain D P s start mid finish duration extra)
    (hi : i < GroupGate.elapsed duration extra a)
    (during : BucketJoint.During P s (start a) (BucketDraw.ticks D.u n) i y)
    (high : 256 < j) (hit : BucketDraw.WritesCell P y j) :
    D.p ≤ j ∧ j < D.next a ∧ j < D.p + D.factor * reserve m n := by
  have live := (path.prefix_frame a hi.le during).1
  obtain ⟨lo,_,lt⟩ := write_interval high (path.writes_on a hi during live j hit)
  exact ⟨lo,lt,lt.trans_le (next_le path.input.layout.pos a)⟩

end Pointer

/-- One uniform price for all draws of every entry covered by the same
original size parameters. The sharper pointer increment is independent
of the price, the binary widths and the incoming free address. -/
theorem contract {B : Cost} (hb : HasRate B 0) :
    HasRate (Unit B) 0 ∧
    ∀ N L m n (D : Data m n) (P : Program) (s : State),
      let f := Meter.limit D.c n + D.u + D.v + 1
      let price := f * Unit B N L
      Input D s.mem → Sizes D P.length (B N L) →
      s.halted = false → At P s.pc (jointProgram s.pc) →
      D.jointCharge s.mem P.length ≤ price ∧ D.jointFuel ≤ price ∧
      (∀ a, D.p < D.next a ∧ D.next a ≤ D.p + f * (2*n + 2*m + 9) ∧
        (D.next a).size ≤ 2 * B N L + 19) ∧
      Contract D P s price ∧
      ∃ μ : PMF (Flow.Exit D.Draw), GroupGate.Joint D P s μ ∧ Flow.Segment P s price μ ∧
        μ.map Flow.Exit.value = Truncate.uniform D.Draw ∧
        ∀ x ∈ μ.support, let z := x.state
          let a := x.value
          Exit D P s price a z x.ticks ∧
          z.pc = s.pc + 770 ∧ z.halted = false ∧ x.ticks ≤ price ∧ z.time ≤ s.time + price ∧
          SameOutside (jointWrites D a) s.mem z.mem ∧
          (∀ j, 256 < j → j < D.p → z.mem j = s.mem j) ∧
          (∀ j ≥ D.next a, z.mem j = s.mem j) ∧
          (Guest.Clean D.p s.mem → Guest.Clean (D.next a) z.mem) ∧
          (GroupGate.observe D.u n z).next = D.next a ∧
          (z.mem 255 = 0 → z.mem 249 = (D.next a : ℤ) ∧ D.Built a z.mem) ∧
          (z.mem 255 = 1 ↔ D.Q < D.u + D.v + D.K a) ∧
          (z.mem 255 = 1 → z.mem 249 = s.mem 249) ∧
          (D.Q < D.K a → z.mem 254 = 0 ∧ z.mem 255 = 1 ∧ D.next a = D.base) := by
  refine ⟨Unit_rate hb,?_⟩
  intro N L m n D P s f price h sizes live place
  have c := physical h sizes live place
  obtain ⟨μ,j,seg,law,all⟩ := c.law
  refine ⟨c.charge,c.fuel,fun a => ⟨past D a,next_le h.layout.pos a,next_bits h.layout.pos sizes a⟩,
    c,μ,j,seg,law,?_⟩
  intro x hx
  have o := all x hx
  exact ⟨o,o.pc,o.live,o.ticks,o.clock,o.outside,o.old,o.above,o.clean,o.observed,
    o.success,o.failed,o.stale,o.absent⟩

-- The actual closed text, relocation and explicit numerical budgets.
#print axioms BucketDraw.code
#print axioms BucketJoint.code
#print axioms GroupBuild.buildText
#print axioms GroupGate.code
#print axioms GroupGate.afterDraw
#print axioms GroupGate.jointText
#print axioms GroupGate.jointProgram
#print axioms GroupGate.joint_length
#print axioms reserve
#print axioms binary
#print axioms steps
#print axioms unitCost
#print axioms Unit
#print axioms combine
#print axioms ShortBits.width
#print axioms scale
#print axioms factor
#print axioms warmSize
#print axioms fee
#print axioms room
#print axioms signed
#print axioms warmFee
#print axioms warmRoom
#print axioms repetitions
#print axioms calls
#print axioms gridFee
#print axioms gridRoom
#print axioms pointerBits
#print axioms ActualTags.bitLift
#print axioms Tiny.zeroQ
#print axioms Trial.left
#print axioms Trial.right
#print axioms Trial.size
#print axioms Trial.requests
#print axioms pairs
#print axioms requests
#print axioms Boundary.allowance

-- Input conversion and the uniform estimates.
#print axioms incoming_of_entries
#print axioms regionWidth_le
#print axioms row_width
#print axioms table_width
#print axioms widths
#print axioms width_iff
#print axioms allocation
#print axioms past
#print axioms next_le
#print axioms ceiling_bits
#print axioms next_bits
#print axioms next_bits_rate
#print axioms write_interval
#print axioms high_write
#print axioms nonemission
#print axioms returned
#print axioms placement
#print axioms limit_bits
#print axioms rate_mono
#print axioms steps_le
#print axioms widths_le
#print axioms price_le
#print axioms polynomial_le
#print axioms steps_unit
#print axioms reserve_unit
#print axioms bounds
#print axioms build_rate
#print axioms Unit_rate
#print axioms uniform
#print axioms incoming_mono
#print axioms combine_rate
#print axioms combined_sizes
#print axioms uniform_inputs

-- Physical runs, prefix guarantees and the joint exit law.
#print axioms estimate
#print axioms Estimate.mono
#print axioms exit_of_outcome
#print axioms Exit.oversize
#print axioms Exit.rejected
#print axioms Exit.stale
#print axioms execute
#print axioms physical
#print axioms Contract.realize
#print axioms Contract.trace
#print axioms contract

-- Fixed schedule and the original warm inputs.
#print axioms limit_rate
#print axioms warmSize_eq
#print axioms warmSize_le
#print axioms warmSize_rate
#print axioms scale_rate_zero
#print axioms factor_rate
#print axioms fee_rate
#print axioms room_rate
#print axioms factor_le
#print axioms room_le
#print axioms cost_le
#print axioms fixed
#print axioms warm_length
#print axioms WarmInput.lengths
#print axioms warm_coefficients
#print axioms signed_rate
#print axioms WarmInput.incoming
#print axioms warmFee_rate
#print axioms warmRoom_rate
#print axioms WarmInput.allocation
#print axioms WarmInput.cost
#print axioms warm

-- Counts, rates and complete chronological histories.
#print axioms hotTurns_length
#print axioms hotTurns_eq
#print axioms walk_eq
#print axioms trial_inputs
#print axioms repetitions_le
#print axioms hotTurns_le
#print axioms labels_rate
#print axioms calls_rate
#print axioms gridFee_rate
#print axioms gridRoom_rate
#print axioms schedule_rate
#print axioms sum_le
#print axioms batch
#print axioms pointerBits_rate
#print axioms Progress.bound
#print axioms propagated
#print axioms cumulative
#print axioms Trial.Valid.request
#print axioms map_pairs
#print axioms pairs_length
#print axioms trial_of_action
#print axioms sequence_cons
#print axioms sequence_split
#print axioms trial_sequence
#print axioms History.length
#print axioms requests_le
#print axioms History.count
#print axioms History.request
#print axioms history_of_walk
#print axioms history_of_driver
#print axioms Request.exit
#print axioms History.price
#print axioms original

-- Boundary proofs, with arbitrary incoming high memory.
#print axioms Boundary.host_bits
#print axioms Boundary.empty_widths
#print axioms Boundary.empty_contract
#print axioms Boundary.left_overflow
#print axioms Boundary.miss_zero
#print axioms Boundary.left_miss
#print axioms Boundary.right_large
#print axioms Boundary.at_limit
#print axioms Boundary.one_more
#print axioms Boundary.signed_data
#print axioms Boundary.signed_widths
#print axioms Boundary.signed_success

end CVPRelease.JoinEnvelope
