import ExactCVP.ReleaseLayerJoin
import ExactCVP.ReleaseLayerInitBoundary

/-!
# Physical initialization of a chronological layer

The two closed setup texts are `middle` and `root`. For a caller image use
`code middle pc` or `code root pc`. The complete texts `withMiddle` and
`withRoot` have the existing consumer immediately after the initializer.

## Inputs and layout

* `Source` contains exactly the logical data, three retained addresses,
  free pointer p and N. `Input` reads d, m, j, u, src, mat, paths from
  100 through 106, p from 113 and N from 114. The root also takes B in 204.
* `Valid` requires N positive and each read-only interval high with end
  at most p. `MiddleHigh` is the middle scan's lower bound on the first
  key. It is automatic for positive u, and holds for all p at least 258.
* Beginning at p, the lengths are n, u, u, u, u, 3c, t, c*n and c, for
  the vector, keys, sides, IDs, home, hits, lanes, new rows and new paths.
  Here n = 15*d+m. Middle uses c = u and t = 2*u. Root uses c = B and
  t = 4*u. The first free address goes into 115. Empty regions need no
  padding. The setup never inspects existing contents of high memory.
* The only indirect stores write the identity permutation. The exact
  step count is 6*u+26, including the failed test when u = 0.

## Contracts

`middle_run` and `root_run` give Compose.Runs with the full consumer space.
`middle_spec` and `root_spec` expose the same interface in an arbitrary
placement, including the physical access trace, prefix bounds and charges.
The setup rate depends on bit lengths only. In particular the root setup
does no work proportional to the numerical quota. `Placed.resources`
bounds sparse storage and the recorded peak at each prefix, relative to
the original memory and peak.

`withMiddle_placed` and `withRoot_placed` also run the consumer. They return
the intermediate CPU as well as the final CPU. Registers 116 through 119
and the existing arrays survive every prefix. The joined middle cost is
linear in u times the polynomial rate. The joined root cost also accounts
for its actual number of emitted pairs, which can exceed u. `middle_reuse`
gives a valid next source with the same matrix, without executing the
next level's loop control.

## Compilation order

After ReleaseLayerJoin, compile the ReleaseLayerInit files with suffixes
Layout, Code, Fill, Arithmetic, Headers, Run, Access, Cost, Placed, Link,
Middle, RootCost, Root, Arena, Resources, Fixture, Tests, Boundary and
finally this entry file.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image, run → execute

namespace CVPRelease.LayerInit

variable {a : Source} {P : Image} {s : CPU} {B : ℕ}

/-- Middle setup at the caller's actual PC. All the conclusions use one
return memory. The frame in `Placed.saved` covers the entire run. -/
theorem middle_spec (h : Valid a) (high : MiddleHigh a) (input : Input a s.mem)
    (live : s.halted = false) (installed : At P s.pc (code middle s.pc)) :
    ∃ z : CPU, MiddlePhysical P s a z ∧
      execute P (6*a.u+26) s = PMF.pure z ∧ z.pc = s.pc+31 ∧ z.halted = false ∧
      LayerJoin.MiddleSpace a.midWindow a.table a.mid a.N ∧
      LayerJoin.Entry a.table a.mid a.N (List.finRange a.u) z.mem ∧
      z.mem 115 = ((a.p+a.n+a.u*(a.n+10) : ℕ) : ℤ) ∧
      (∀ i < a.u, z.mem (a.ids+i) = (i : ℤ)) ∧
      Runs a.midWindow middle s.mem (ticks a.u) (writes a)
        (fun v => v = z.mem ∧ MiddleReady a s.mem v) ∧
      SameOutside (writes a) s.mem z.mem ∧ PrefixIn middle s.mem (ticks a.u) (writes a) ∧
      WritePrefix P s (ticks a.u) (writes a) ∧ RouteKeysRAM.Paid P s z (ticks a.u) ∧
      z.time ≤ s.time + (a.u+1)*timeRate a.N.size (address a a.u s.pc) := by
  obtain ⟨z,r⟩ := middle_placed h high input live installed
  have v := r.returned.value
  refine ⟨z,r,by rw [← ticks_eq]; exact r.returned.span.run,r.pc,r.returned.live,v.space,v.entry,
    ?_,v.ids,r.sameRun,r.returned.frame,r.returned.prefixIn,r.returned.writes,r.charged,r.time⟩
  rw [← a.middle_cells]
  exact v.endPtr

/-- All root capacity computations use the live quota and leave it intact.
The condition j = 0 is needed only when calling the root consumer. -/
theorem root_spec (h : Valid a) (input : Input a s.mem) (quota : s.mem 204 = (B : ℤ))
    (live : s.halted = false) (installed : At P s.pc (code root s.pc)) :
    ∃ z : CPU, RootPhysical P s a B z ∧
      execute P (6*a.u+26) s = PMF.pure z ∧ z.pc = s.pc+31 ∧ z.halted = false ∧
      LayerJoin.RootSpace (a.topWindow B) a.table (a.top B) a.N B ∧
      LayerJoin.Entry a.table (a.top B) a.N (List.finRange a.u) z.mem ∧
      z.mem 204 = (B : ℤ) ∧ z.mem 115 = ((a.p+a.n+8*a.u+B*(a.n+4) : ℕ) : ℤ) ∧
      (∀ i < a.u, z.mem (a.ids+i) = (i : ℤ)) ∧
      Runs (a.topWindow B) root s.mem (ticks a.u) (writes a)
        (fun v => v = z.mem ∧ RootReady a B s.mem v) ∧
      SameOutside (writes a) s.mem z.mem ∧ PrefixIn root s.mem (ticks a.u) (writes a) ∧
      WritePrefix P s (ticks a.u) (writes a) ∧ RouteKeysRAM.Paid P s z (ticks a.u) ∧
      z.time ≤ s.time + (a.u+1)*timeRate a.N.size (address a B s.pc) := by
  obtain ⟨z,r⟩ := root_placed h input quota live installed
  have v := r.returned.value
  refine ⟨z,r,by rw [← ticks_eq]; exact r.returned.span.run,r.pc,r.returned.live,v.space,v.entry,
    v.quota,?_,v.ids,r.sameRun,r.returned.frame,r.returned.prefixIn,r.returned.writes,r.charged,r.time⟩
  rw [← a.root_cells B]
  exact v.endPtr

/-- In the combined image the first return is the physical entry of
LayerJoin.middle. The result includes both complete charged runs, and
the next row and path buffers keep their original, separate addresses. -/
theorem withMiddle_spec (h : Valid a) (high : MiddleHigh a) (input : Input a s.mem)
    (live : s.halted = false) (installed : At P s.pc (code withMiddle s.pc)) :
    ∃ (w z : CPU) (k : ℕ), MiddleLinked P s a w z k ∧
      execute P (ticks a.u) s = PMF.pure w ∧ w.pc = s.pc+31 ∧
      At P w.pc (LayerJoin.middleCode w.pc) ∧
      LayerJoin.Entry a.table a.mid a.N (List.finRange a.u) w.mem ∧
      execute P k w = PMF.pure z ∧ execute P (ticks a.u+k) s = PMF.pure z ∧
      z.pc = s.pc+461 ∧ z.halted = false ∧ MiddleResult a w.mem z.mem ∧
      z.mem 115 = (a.midWindow.hi : ℤ) ∧ z.mem 212 = ((nextSource a).u : ℤ) ∧
      LayerJoin.Resident (nextSource a).table z.mem ∧
      PrefixIn withMiddle s.mem (ticks a.u+k) (middleWrites a) ∧
      ticks a.u+k ≤ (a.u+1)*(26+LayerJoin.stepRate a.n a.j a.table.pathBits) ∧
      z.time ≤ s.time + (a.u+1)*joinedRate a.n a.j a.table.coeffBits a.table.pathBits
        a.u.size (2*a.N).size (address a a.u s.pc) := by
  obtain ⟨w,z,k,l⟩ := withMiddle_placed h high input live installed
  have init := l.initial.returned
  have res := l.returned.value
  exact ⟨w,z,k,l,init.span.run,l.initial.pc,l.continuation,init.value.entry,
    l.consumer.span.run,l.returned.span.run,l.returned.pc,l.returned.live,res,
    (res.kept 115 (.inl (by decide))).trans init.value.endPtr,res.emitted.input.args.count,
    ⟨res.resident.coeff,res.resident.matrix,res.resident.paths⟩,l.returned.prefixIn,
    l.returned.bound.trans (middle_bound a),middle_time l⟩

/-- The consumer debits the original quota in 204. This bound charges
for the count it actually returns, including when B is much larger. -/
theorem withRoot_spec (h : Valid a) (input : Input a s.mem) (quota : s.mem 204 = (B : ℤ))
    (level : a.j = 0) (live : s.halted = false) (installed : At P s.pc (code withRoot s.pc)) :
    ∃ (w z : CPU) (k : ℕ), RootLinked P s a B w z k ∧
      execute P (ticks a.u) s = PMF.pure w ∧ w.pc = s.pc+31 ∧
      At P w.pc (LayerJoin.rootCode w.pc) ∧
      LayerJoin.Entry a.table (a.top B) a.N (List.finRange a.u) w.mem ∧ w.mem 204 = (B : ℤ) ∧
      execute P k w = PMF.pure z ∧ execute P (ticks a.u+k) s = PMF.pure z ∧
      z.pc = s.pc+469 ∧ z.halted = false ∧ RootResult a B w.mem z.mem ∧
      z.mem 115 = ((a.topWindow B).hi : ℤ) ∧ z.mem 212 = (count a B : ℤ) ∧
      z.mem 212 = s.mem 204 - z.mem 204 ∧ count a B ≤ B ∧
      PrefixIn withRoot s.mem (ticks a.u+k) (rootWrites a B) ∧
      ticks a.u+k ≤ (a.u+count a B+1)*(26+LayerJoin.stepRate a.n a.j a.table.pathBits) ∧
      z.time ≤ s.time + (a.u+count a B+1)*joinedRate a.n a.j a.table.coeffBits
        a.table.pathBits a.u.size (2*a.N).size (address a B s.pc) := by
  obtain ⟨w,z,k,l⟩ := withRoot_placed h input quota level live installed
  have init := l.initial.returned
  have res := l.returned.value
  exact ⟨w,z,k,l,init.span.run,l.initial.pc,l.continuation,init.value.entry,init.value.quota,
    l.consumer.span.run,l.returned.span.run,l.returned.pc,l.returned.live,res,
    (res.kept 115 (.inl (by decide))).trans init.value.endPtr,res.emitted.input.args.count,
    by rw [res.debit,init.value.saved],LayerJoin.topHits_le ..,l.returned.prefixIn,
    l.returned.bound.trans (root_bound a B),root_time l⟩

#print axioms shapeOps
#print axioms baseOps
#print axioms middleOps
#print axioms rootOps
#print axioms outputOps
#print axioms idOps
#print axioms fill
#print axioms headers
#print axioms middle
#print axioms root
#print axioms withMiddle
#print axioms withRoot
#print axioms code
#print axioms ticks
#print axioms Source.table
#print axioms Source.buffers
#print axioms Source.stop
#print axioms Source.window
#print axioms narrow
#print axioms address
#print axioms address_eq
#print axioms addressBound
#print axioms operandBound
#print axioms unitBound
#print axioms timeRate
#print axioms joinedRate
#print axioms Tests.caller

#print axioms middle_size
#print axioms root_size
#print axioms withMiddle_size
#print axioms withRoot_size
#print axioms Source.cells
#print axioms Source.middle_cells
#print axioms Source.root_cells
#print axioms Source.idsEnd
#print axioms Valid.high
#print axioms Valid.ids
#print axioms Valid.room
#print axioms Valid.source
#print axioms Valid.nonempty
#print axioms Valid.stride
#print axioms middle_high
#print axioms mem_loop
#print axioms mem_header
#print axioms mem_writes
#print axioms Valid.excludes
#print axioms Valid.keep
#print axioms Preserved.input
#print axioms Counting.ctrl
#print axioms direct_block
#print axioms enough_narrow
#print axioms enough_full
#print axioms Enough.base
#print axioms Enough.room
#print axioms Enough.count
#print axioms Enough.cap
#print axioms registers
#print axioms select_middle
#print axioms select_root
#print axioms Registers.after_fill
#print axioms SetupRun.runs
#print axioms store_cells
#print axioms ticks_eq
#print axioms ticks_le
#print axioms double_size
#print axioms dim_size
#print axioms operands_le
#print axioms unit_le
#print axioms full_unit_le
#print axioms place
#print axioms protected_sub
#print axioms keep_both
#print axioms link
#print axioms combined_steps
#print axioms Linked.time
#print axioms next_valid
#print axioms middle_done
#print axioms middle_bound
#print axioms scan_ticks
#print axioms root_producer
#print axioms root_done
#print axioms root_bound
#print axioms arena_high
#print axioms middle_arena
#print axioms root_arena
#print axioms resources
#print axioms Tests.quota
#print axioms Tests.entry
#print axioms Tests.signed_valid
#print axioms Tests.high_cell
#print axioms Tests.signed_input
#print axioms Tests.empty_valid
#print axioms Tests.empty_input
#print axioms Tests.burst_valid
#print axioms Tests.burst_input
#print axioms Tests.placed
#print axioms Tests.noRows_valid
#print axioms Tests.noRows_input
#print axioms middle_clean
#print axioms root_clean
#print axioms withMiddle_clean
#print axioms withRoot_clean
#print axioms space
#print axioms middle_space
#print axioms middle_iff
#print axioms root_space
#print axioms shape_exact
#print axioms base_exact
#print axioms middle_cap
#print axioms root_cap
#print axioms output_exact
#print axioms headers_exact
#print axioms id_step
#print axioms fill_exact
#print axioms setup_exact
#print axioms middle_exact
#print axioms root_exact
#print axioms middle_run
#print axioms root_run
#print axioms middle_positive
#print axioms root_positive
#print axioms middle_zero
#print axioms root_zero
#print axioms store_order
#print axioms stores_once
#print axioms store_coverage
#print axioms writes_card
#print axioms access_bound
#print axioms address_le
#print axioms time_bound
#print axioms run_storage
#print axioms Placed.resources
#print axioms middle_resources
#print axioms root_resources
#print axioms middle_placed
#print axioms root_placed
#print axioms Placed.reserved
#print axioms Placed.high_frame
#print axioms Placed.no_high_access
#print axioms root_consumer
#print axioms withMiddle_run
#print axioms withRoot_run
#print axioms withMiddle_capacity
#print axioms withRoot_capacity
#print axioms withMiddle_placed
#print axioms withRoot_placed
#print axioms Linked.reserved
#print axioms middle_high_frame
#print axioms root_high_frame
#print axioms middle_reuse
#print axioms middle_time
#print axioms root_time
#print axioms root_linear
#print axioms middle_spec
#print axioms root_spec
#print axioms withMiddle_spec
#print axioms withRoot_spec
#print axioms Tests.unprepared
#print axioms Tests.signed_setup
#print axioms Tests.placed_middle
#print axioms Tests.empty_middle
#print axioms Tests.empty_root
#print axioms Tests.zero_quota
#print axioms Tests.placed_root
#print axioms Tests.placed_empty_middle
#print axioms Tests.placed_empty_root
#print axioms Tests.lowest_empty

end CVPRelease.LayerInit
