import ExactCVP.ReleasePickTicket
import ExactCVP.ReleaseReverseRAM
import ExactCVP.ReleaseWeighAll
import ExactCVP.ReleasePickRowCases
import ExactCVP.ReleasePickRowAccess

/-!
# A physical conditional leaf from a nonempty shared table

The 103-instruction fragment `pickAndCopy` enters with the PickTicket
registers in 210–214, row zero at the address in 217, and the reverse
header in 248–255 except for 253. Its only high writes are the selected
suffix at vec+k through vec+n−1. The 486-instruction fragment `text`
continues immediately with the reverse loop.

* `prefix_path` and `prefix_runs` handle arbitrary positive tables. The
  exact load list is the picker trace followed by one descending record.
* `runs` and `placed` specialize the prefix to `ReverseRAM.seriesTable`.
  `Handoff.exact` exposes the word-level ABI and `Handoff.reverse` gives
  the actual input of `ReverseRAM.seriesPart`. `Result.physical` states
  the effective-address equations directly in terms of the entry registers.
* `release` accepts the original prepared tape and flat arrays. The
  joined contracts `prepared_runs` and `prepared_placed` also identify the
  sheared result with `SeriesRows.prepare` on this same tape.
* `placed_release` exposes both the first return and the entire access
  trace. `no_record_write` rules out transient writes. For disjoint
  read regions `loaded_record_iff` identifies every source field load.
* `prefixSteps`, `joinedSteps` and `addressBudget` use the binary length
  of the row count. `Charged.trace` is the sum of the real instruction
  costs in the host. The final shear and shared preprocessing are external.

The caller handles an empty list separately. There is no fresh scratch
precondition. `packed_input` gives witnesses over arbitrary old memory.

Dependency order after the supplied imports is Total, Text, Split, Cell,
Copy, Meter, Batch, Path, Leaf, Handoff, Arrays, Budget, Placed, Join, Execution,
Prepared, Packed, Example, Boundary, Cases, Access and then this file.
-/

namespace CVPRelease.PickRow

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open CenterBits
open ScalarBounds (tapeBound)
open IntegerReverse (tapeBits)

variable {d r D k H Y : ℕ} {a : Bases} {m : Memory} {P : Program} {s : State}
    {c : Prepared d r D k}

/-- The physical prefix on the entire original tape. The starting state
need not contain a reverse pointer, selected index, total or destination word. -/
theorem release (b : Separated c.leaf a) (hq : 0 < c.Q) (hy : c.leaf.Small Y)
    (arrays : Arrays c.leaf a m) (tags : Pilot.B.Tagged m a.src (List.ofFn c.tape)) :
    let x := c.leaf
    let i := x.batch.index
    Runs (x.prefixWindow a Y) pickAndCopy m x.cost (writes a.vec (15*d+r) k) (fun u =>
      Handoff x a u ∧
      u 215 = (i.val : ℤ) ∧ u 216 = (x.batch.failure.toNat : ℤ) ∧
      u 253 = ((a.src + (c.nOrig^3+2)*Nat.clog 2 (Suffix.total x.tab) : ℕ) : ℤ) ∧
      WordsAt u (a.vec+k) (vw (c.xs.get i)) ∧
      Pilot.B.Tagged u a.src (List.ofFn c.tape) ∧
      Pilot.B.Tagged u (u 253).toNat ((List.ofFn c.tape).drop x.batch.first) ∧
      ReverseRAM.Input (ReverseRAM.seriesPart c.A c.hk c.t c.xs c.pos c.variance
        c.nOrig c.J c.M x.tape) (x.reverse a) u ∧
      (∀ l, 248 ≤ l → l ≤ 255 → l ≠ 253 → u l = m l) ∧
      ∀ l, 256 < l → (l < a.vec+k ∨ a.vec+(15*d+r) ≤ l) → u l = m l) := by
  intro x i
  apply (runs b (c.variance_pos hq) hy (c.input arrays tags)).result
  intro u fr out
  refine ⟨out,out.index,out.flag,out.cursor,out.suffix,?_,?_,out.reverse,
    fun l lo hi ne => descriptors b.vecHigh fr l (by omega),fun _ high away => kept fr high away⟩
  · rw [← c.tape_eq]
    exact out.tags
  · rw [out.cursor, Int.toNat_natCast, (c.slices (a := a) tags).2.1]
    exact out.reverse.tags

/-- The physical prefix at a live caller PC. Both frames, every indirect
load, the prepared input and the actual charges refer to this one execution. -/
theorem placed_release (b : Separated c.leaf a) (hq : 0 < c.Q) (hy : c.leaf.Small Y)
    (arrays : Arrays c.leaf a s.mem) (tags : Pilot.B.Tagged s.mem a.src (List.ofFn c.tape))
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered pickAndCopy) s.pc)) :
    let x := c.leaf
    let t := x.batch.ticks
    let E := writes a.vec (15*d+r) k
    ∃ z, Handoff x a z.mem ∧
      Charged (x.prefixWindow a Y) P pickAndCopy s z t x.cost (x.prefixTime a s.pc Y) E ∧
      run P t s = PMF.pure z ∧ z.pc = s.pc+103 ∧ z.halted = false ∧
      PrefixIn pickAndCopy s.mem t E ∧ SameOutside E s.mem z.mem ∧
      Ticket.Executed P E s t (x.batch.reads a) ∧
      (x.batch.reads a).length ≤ 1+x.batch.first+(Nat.log 2 c.xs.length+1)+(15*d+r-k) ∧
      t ≤ prefixSteps (15*d+r) x.p c.xs.length.size ∧ z.time ≤ s.time + x.prefixTime a s.pc Y ∧
      z.mem 204 = s.mem (a.sums + (c.xs.length-1)) ∧
      (∀ j : Fin (15*d+r-k), z.mem (a.vec+k+j.val) =
        s.mem (a.table + (z.mem 215).toNat * (15*d+r-k) + j.val)) ∧
      (∀ j ≤ t, ∀ v ∈ (run P j s).support, Input x a v.mem ∧
        (∀ l, 248 ≤ l → l ≤ 255 → l ≠ 253 → v.mem l = s.mem l) ∧
        ∀ l, 256 < l → (l < a.vec+k ∨ a.vec+(15*d+r) ≤ l) → v.mem l = s.mem l) ∧
      ∀ extra, run P (t+extra) s = run P extra z := by
  intro x t E
  have h := c.input arrays tags
  have hv := c.variance_pos hq
  obtain ⟨z,out,all⟩ := placed b hv hy h live
  obtain ⟨pay,loads,keep⟩ := all P code
  obtain ⟨saved,_,copy⟩ := out.toResult.physical h.toResident
  simp only [h.ptr,h.len,h.vecPtr,h.cut,h.tablePtr,h.dim,Int.toNat_natCast] at saved copy
  exact ⟨z,out,pay,pay.returned,pay.pc,pay.live,pay.written,pay.frame,loads,
    x.batch.reads_bound a,pay.count.trans (cost_le hv),pay.cost,saved,copy,keep,pay.resume⟩

/-- The final RAM words are the unsheared coefficients. Both the
exhaustion bit and the selected record remain observable after the join. -/
theorem prepared_runs (b : Separated c.leaf a) (hq : 0 < c.Q) (hn : 0 < c.nOrig)
    (hy : c.leaf.Small Y) (fields : Chart c.leaf H)
    (arrays : Arrays c.leaf a m) (tags : Pilot.B.Tagged m a.src (List.ofFn c.tape)) :
    let x := c.leaf
    Runs (x.joinedWindow a H Y) text m (x.joinedCost H Y) (joinedWrites a.vec (15*d+r) k)
      (fun z => Joined x a H Y z ∧ WordsAt z a.vec (vw x.problem.answer) ∧
        Shear.applyT c.M c.J (fun j => z (a.vec+j.val)) =
          (SeriesRows.prepare c.A c.hk c.t c.Q c.nOrig c.i c.J c.xs).read c.M c.tape) := by
  intro x
  exact (joined_runs b (c.variance_pos hq) hy (c.precision_pos hn) fields (c.input arrays tags)).result
    fun _ _ out => ⟨out,out.result.words,c.read_eq out⟩

/-- The two physical returns and the exact prepared output at an arbitrary PC. -/
theorem prepared_placed (b : Separated c.leaf a) (hq : 0 < c.Q) (hn : 0 < c.nOrig)
    (hy : c.leaf.Small Y) (fields : Chart c.leaf H)
    (arrays : Arrays c.leaf a s.mem) (tags : Pilot.B.Tagged s.mem a.src (List.ofFn c.tape))
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered text) s.pc)) :
    let x := c.leaf
    ∃ y z fuel, Execution P s y z x a H Y fuel ∧
      run P x.batch.ticks s = PMF.pure y ∧ y.pc = s.pc+103 ∧
      run P (x.batch.ticks+fuel) s = PMF.pure z ∧ z.pc = s.pc+486 ∧ z.halted = false ∧
      PrefixIn text s.mem (x.batch.ticks+fuel) (joinedWrites a.vec (15*d+r) k) ∧
      SameOutside (joinedWrites a.vec (15*d+r) k) s.mem z.mem ∧
      x.batch.ticks+fuel ≤ joinedSteps (15*d+r) x.p c.xs.length.size H Y ∧
      z.time ≤ s.time + x.joinedTime a s.pc H Y ∧
      z.peak ≤ max s.peak (space s.mem + 2*x.joinedTime a s.pc H Y) ∧
      WordsAt z.mem a.vec (vw x.problem.answer) ∧
      Shear.applyT c.M c.J (fun j => z.mem (a.vec+j.val)) =
        (SeriesRows.prepare c.A c.hk c.t c.Q c.nOrig c.i c.J c.xs).read c.M c.tape ∧
      ∀ extra, run P (x.batch.ticks+fuel+extra) s = run P extra z := by
  intro x
  have hv := c.variance_pos hq
  obtain ⟨y,z,fuel,all⟩ := joined_placed b hv hy (c.precision_pos hn) fields
    (c.input arrays tags) live
  have e := all P code
  exact ⟨y,z,fuel,e,e.picked,e.pcs.1,e.charged.returned,e.pcs.2.1,e.charged.live,
    e.charged.written,e.charged.frame,e.charged.count.trans (joined_bound hv H Y),
    e.charged.cost,e.charged.peak,e.result.result.words,c.read_eq e.result,e.charged.resume⟩

-- Fixed programs and the saved-cell check.
#print axioms PickTicket.pickText
#print axioms predOps
#print axioms Setup.sizeText
#print axioms splitOps
#print axioms splitText
#print axioms rowOps
#print axioms copyOps
#print axioms copyLoop
#print axioms copyText
#print axioms pickAndCopy
#print axioms ReverseRAM.text
#print axioms text
#print axioms avoidsTotal

-- Reference values, clocks and exact load lists.
#print axioms Bases.reverse
#print axioms Batch.first
#print axioms Batch.front
#print axioms Batch.back
#print axioms Batch.fallback
#print axioms Batch.index
#print axioms Batch.selected
#print axioms Batch.failure
#print axioms inclusive
#print axioms searchCost
#print axioms searchLog
#print axioms pickerTicks
#print axioms pickerReads
#print axioms rowBase
#print axioms rowReads
#print axioms Batch.ticks
#print axioms Batch.reads
#print axioms Leaf.p
#print axioms Leaf.w
#print axioms Leaf.tab
#print axioms Leaf.last
#print axioms Leaf.batch
#print axioms Leaf.problem
#print axioms Leaf.reverse
#print axioms Leaf.length
#print axioms Prepared.reader
#print axioms Prepared.variance
#print axioms Prepared.leaf
#print axioms packed

-- Fuel, data widths and placement costs.
#print axioms splitTicks
#print axioms copyTicks
#print axioms budget
#print axioms high
#print axioms window
#print axioms prefixWidth
#print axioms joinedWidth
#print axioms prefixSteps
#print axioms joinedSteps
#print axioms baseBits
#print axioms addressBudget
#print axioms Leaf.window
#print axioms Leaf.prefixWindow
#print axioms Leaf.joinedWindow
#print axioms Leaf.cost
#print axioms Leaf.joinedCost
#print axioms Leaf.price
#print axioms Leaf.prefixTime
#print axioms Leaf.joinedTime

-- Physical correctness, pricing and boundary tests.
#print axioms prefix_size
#print axioms text_size
#print axioms prefix_clean
#print axioms text_clean
#print axioms mem_split
#print axioms mem_copy
#print axioms mem_writes
#print axioms kept
#print axioms joined_kept
#print axioms slice_iff
#print axioms attempts_checked
#print axioms attempts_total
#print axioms pick_total
#print axioms predecessor
#print axioms offset
#print axioms split_path
#print axioms copy_cell
#print axioms loop_path
#print axioms row_path
#print axioms copy_path
#print axioms inclusive_eq
#print axioms pickerTicks_eq
#print axioms pickerReads_eq
#print axioms rowReads_addresses
#print axioms Batch.status
#print axioms Batch.fallback_of_failure
#print axioms Batch.read_addresses
#print axioms Batch.reads_bound
#print axioms Batch.ticks_eq
#print axioms Batch.reads_eq
#print axioms loaded_record_iff
#print axioms no_record_write
#print axioms Result.physical
#print axioms Resident.frame
#print axioms Result.ticket
#print axioms Result.status
#print axioms Result.exhausted
#print axioms prefix_path
#print axioms prefix_runs
#print axioms Leaf.table_eq
#print axioms Leaf.index_eq
#print axioms Leaf.suffix_eq
#print axioms Leaf.tape_eq
#print axioms Leaf.first_eq
#print axioms Leaf.reverse_eq
#print axioms Leaf.size_bounds
#print axioms records_iff
#print axioms cumulative_iff
#print axioms input_iff
#print axioms of_weighAll
#print axioms handoff_path
#print axioms Handoff.exact
#print axioms runs
#print axioms placed
#print axioms budget_eq
#print axioms Leaf.log_size
#print axioms cost_le
#print axioms address_le
#print axioms price_le
#print axioms joined_bound
#print axioms Return.seq
#print axioms Return.runs
#print axioms Return.charge
#print axioms Charged.resume
#print axioms Shared.frame
#print axioms stages
#print axioms reverse_schedule
#print axioms joined_runs
#print axioms joined_placed
#print axioms Execution.runs
#print axioms Execution.pcs
#print axioms Prepared.length_eq
#print axioms Prepared.tape_eq
#print axioms Prepared.slices
#print axioms Prepared.read_eq
#print axioms packed_input
#print axioms full_cut
#print axioms unit_total
#print axioms Boundary.test
#print axioms Boundary.report
#print axioms Boundary.score_eq
#print axioms Boundary.table_eq
#print axioms Boundary.chart
#print axioms Boundary.zero_and_exhaustion
#print axioms Boundary.last_row
#print axioms Boundary.joined_dirty
#print axioms release
#print axioms placed_release
#print axioms prepared_runs
#print axioms prepared_placed

end CVPRelease.PickRow
