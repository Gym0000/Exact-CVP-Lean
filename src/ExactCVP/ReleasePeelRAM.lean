import ExactCVP.ReleaseLayerInit
import ExactCVP.ReleaseRouteSuffix
import ExactCVP.ReleasePeelRAMReadback
import ExactCVP.ReleasePeelRAMPlacedTests

/-!
# Physical chronological peel and capped root

`program` is closed structured RAM text. The only image parameter of
`code` is the relocation PC. The middle call starts at relative PC 3,
the header update at 464, the quota copy at 473 and the root call at
475. The live return is at 944. Register 256 is compiler control.

The source obeys `LayerInit.Valid`, with free pointer at least 258.
Use `LayerInit.Input` for registers 100 through 106, 113, 114 and the
three resident arrays. Register 116 supplies the initial quota. No other
input words are constrained. In particular the identity permutations,
key tables, scratch addresses and old register 204 are unrestricted.

* `run` and `capacity_run` give composable Runs judgments. The latter uses
  only input parameters for its window, budget and write set.
* `spec` returns a placed execution. The same CPU witnesses the ordered
  coefficient words, count in 212, output bases in 110 and 111, first
  free address in 115 and remaining quota in 204. The original quota is
  still in 116. `Output.readback_eq` recovers the list from the physical
  base and count. `online_spec` specializes to original records.
* `breakpoints` and `Guard.visit` locate every pass in that execution.
  `Round.registers` gives the exact register transfers. `Guard.stable`
  covers the old high arrays across all subsequent prefixes.
  `SplitRun.inactive` and `SplitRun.inactive_middle` also protect the
  unused portions of the allocated hit and output buffers.
* `drift` and `free_eq` use actual successive row counts. `budget_actual`
  and `time_actual` charge the emitted count once. `ticks_le`, `time_le`
  and `time_formula` give uniform bounds with external factor u+B+1.

Compile the ReleasePeelRAM sources with suffixes Code, Adapter, Link,
Window, Round, Loop, Output, Run, Frame, Ticks, Cost, Active, Visits,
Online, Boundary, Capacity, Readback, Fixture, Examples, Tests and PlacedTests,
then this entry file.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.PeelRAM
open LayerInit (Source Valid nextSource)

open CVP.PairStream

variable {a : Source} {P : Image} {s z : CPU} {m : Mem} {B k pc : ℕ}

/-- The installed instructions contain one physical copy of each call site. -/
theorem sites (installed : At P pc (code pc)) :
    P[pc]? = some (.jmpPos 102 (pc+3)) ∧
    At P (pc+3) (LayerInit.code LayerInit.withMiddle (pc+3)) ∧
    At P (pc+464) (LayerInit.code (block advanceOps) (pc+464)) ∧
    At P (pc+471) [.const ctl 1,.jmpPos ctl pc] ∧
    At P (pc+473) (LayerInit.code (block quotaOps) (pc+473)) ∧
    At P (pc+475) (LayerInit.code LayerInit.withRoot (pc+475)) := by
  have atLoop : At P pc (fragment ctl (.whilePos 102 (lowered body)) pc) := installed.first
  obtain ⟨test,_,branch,back⟩ := atLoop.whileParts
  exact ⟨test,branch.first,branch.second,back,installed.second.first,installed.second.second⟩

/-- A memory-only call with a uniform tick budget and the active write set. -/
theorem run (h : Valid a) (high : 258 ≤ a.p) (input : LayerInit.Input a m)
    (quota : m 116 = (B : ℤ)) :
    Runs (window a B) program m (tickBound a B) (writes a B) (Output a B) :=
  (program_run h high ⟨input,quota⟩).mono (Finset.Subset.refl _) (ticks_le ..) (fun _ _ o => o)

/-- Each breakpoint exposes the input of an actual layer. All those input
arrays can still be read after root emission, including the initial ones. -/
theorem breakpoints (r : Physical P a B s z k) (h : Valid a) (high : 258 ≤ a.p)
    (live : s.halted = false) (installed : At P s.pc (code s.pc)) (i : ℕ) (hi : i ≤ a.j) :
    ∃ u f, Guard (window a B) P a B s z k i u f ∧
      execute P f s = PMF.pure u ∧ u.pc = s.pc ∧ u.mem 102 = ((a.j-i : ℕ) : ℤ) ∧
      u.mem 113 = ((a.p+i*a.n+traffic a i*(a.n+10) : ℕ) : ℤ) ∧
      LayerJoin.Resident (descend a i).table z.mem := by
  obtain ⟨u,f,g⟩ := r.guard h (enough ..) live installed hi
  exact ⟨u,f,g,g.run,g.pc,g.level,g.advance,g.resident (descend_valid h high i).1⟩

/-- Complete placed contract with no input bound on scratch contents,
caller PC, initial time or initial peak. The coefficient table is read
using the very pointer published by the machine. -/
theorem spec (h : Valid a) (high : 258 ≤ a.p) (input : LayerInit.Input a s.mem)
    (quota : s.mem 116 = (B : ℤ)) (live : s.halted = false)
    (installed : At P s.pc (code s.pc)) :
    let ys := Peel.go a.M (Shear.order a.d a.m) a.N B a.j
      (List.ofFn fun i => (a.R i,a.X i))
    ∃ z : CPU, ∃ k,
      Physical P a B s z k ∧ execute P k s = PMF.pure z ∧
      z.pc = s.pc+944 ∧ z.halted = false ∧ z.mem 102 = 0 ∧
      z.mem 110 = (dest a B : ℤ) ∧ z.mem 111 = (routes a B : ℤ) ∧
      z.mem 115 = (firstFree a B : ℤ) ∧ firstFree a B ≤ ceiling a B ∧
      z.mem 212 = (ys.length : ℤ) ∧ ys.length ≤ B ∧
      z.mem 204 = ((B-ys.length : ℕ) : ℤ) ∧ z.mem 116 = s.mem 116 ∧
      z.mem 212 = s.mem 116 - z.mem 204 ∧
      readback a.n z.mem = ys ∧
      WordsAt z.mem (dest a B) (cw ys) ∧ Edge.TableAt z.mem (z.mem 110).toNat ys.get ∧
      Edge.RegionFits z.mem (z.mem 110).toNat ((z.mem 212).toNat*a.n) a.table.coeffBits ∧
      Runs (capacity a B) program s.mem (tickBound a B) (arena a B)
        (fun v => v = z.mem ∧ Output a B v) ∧
      SameOutside (writes a B) s.mem z.mem ∧ PrefixIn program s.mem k (writes a B) ∧
      WritePrefix P s k (writes a B) ∧
      (∀ j ≤ k, ∀ v ∈ (execute P j s).support,
        LayerJoin.Resident a.table v.mem ∧ ∀ q, Retained a B q → v.mem q = s.mem q) ∧
      RouteKeysRAM.Paid P s z k ∧ k ≤ tickBound a B ∧
      z.time ≤ s.time + timeBound a B s.pc ∧ LayerInit.Resources P s k (timeBound a B s.pc) := by
  intro ys
  obtain ⟨z,k,r⟩ := placed h high ⟨input,quota⟩ live installed
  have o := r.returned.value
  have total := o.total.trans quota.symm
  exact ⟨z,k,r,r.returned.span.run,r.returned.pc,r.returned.live,o.level,o.base,o.pathBase,
    o.free,free_le ..,o.count,answer_le ..,o.left,total,by rw [← total]; exact o.debit,
    o.readback_eq,o.words,o.lookup.2,o.fit,(same_capacity_run r h high).1,
    r.exactPath.frame,r.exactPath.writes,
    r.returned.writes,fun _ hj _ hv =>
      ⟨r.resident h ⟨input,quota⟩ hj hv,fun _ hq => r.frame h high hj hv hq⟩,
    r.paid,r.ticks,time_le r,resources r⟩

/-- The online result is a list equality in chronological occurrence order.
The two extra hypotheses describe the original records and their depth.
They impose no condition on the scratch memory. -/
theorem online_spec (h : Valid a) (high : 258 ≤ a.p) (input : LayerInit.Input a s.mem)
    (quota : s.mem 116 = (B : ℤ)) (live : s.halted = false)
    (installed : At P s.pc (code s.pc)) (xs : List (RouteLayer.Item a.N a.n))
    (packed : rows a = xs.map RouteLayer.pack) (depth : ∀ x ∈ xs, x.inner.length = a.j) :
    let ys := (outputs (RouteKey.rowRules a.M (Shear.order a.d a.m)) xs).take B
    ∃ z : CPU, ∃ k, Physical P a B s z k ∧ execute P k s = PMF.pure z ∧
      answer a B = ys ∧ readback a.n z.mem = ys ∧
      z.mem 110 = (dest a B : ℤ) ∧ z.mem 115 = (firstFree a B : ℤ) ∧
      z.mem 212 = (ys.length : ℤ) ∧ z.mem 204 = ((B-ys.length : ℕ) : ℤ) ∧
      WordsAt z.mem (dest a B) (cw ys) ∧
      (∀ i : Fin ys.length, ∀ j : Fin a.n, z.mem (dest a B+i.val*a.n+j.val) = ys.get i j) ∧
      (∀ i < ys.length, z.mem (routes a B+i) = 0) ∧
      k ≤ tickBound a B ∧ z.time ≤ s.time + timeBound a B s.pc := by
  intro ys
  obtain ⟨z,k,r⟩ := placed h high ⟨input,quota⟩ live installed
  have o := r.returned.value
  obtain ⟨len,left,words,table⟩ := o.online xs packed depth
  have eq : answer a B = ys := chronological B xs packed depth
  have zero := o.consumed xs packed depth
  rw [eq] at zero
  exact ⟨z,k,r,r.returned.span.run,eq,o.readback_eq.trans eq,o.base,o.free,len,left,words,
    table,zero,r.ticks,time_le r⟩

#print axioms advanceOps
#print axioms quotaOps
#print axioms body
#print axioms loop
#print axioms finish
#print axioms program
#print axioms code
#print axioms program_size
#print axioms length
#print axioms program_clean
#print axioms body_size
#print axioms loop_size
#print axioms finish_size
#print axioms body_clean
#print axioms loop_clean
#print axioms finish_clean
#print axioms next_level
#print axioms next_ptr
#print axioms next_rows
#print axioms bottom_zero
#print axioms bottom_step
#print axioms answer_zero
#print axioms answer_length
#print axioms chronological
#print axioms mem_advance
#print axioms Entry.keep
#print axioms Entry.ctrl
#print axioms resident_transfer
#print axioms resident_keep
#print axioms link
#print axioms descend_dim
#print axioms halve
#print axioms bottom_dim
#print axioms bottom_level
#print axioms ptr_le
#print axioms free_step
#print axioms dest_step
#print axioms routes_step
#print axioms middle_end
#print axioms enough
#print axioms Enough.room
#print axioms Enough.level
#print axioms Enough.layer
#print axioms Round.bound
#print axioms control_mem
#print axioms exit_path
#print axioms exit_return
#print axioms LoopReturn.placed
#print axioms answer_le
#print axioms words_iff
#print axioms Output.total
#print axioms Output.level
#print axioms Output.layout
#print axioms SplitRun.saved
#print axioms fixed_protected
#print axioms body_fixed
#print axioms finish_fixed
#print axioms descend_valid
#print axioms loop_fixed
#print axioms body_high
#print axioms finish_high
#print axioms descend_ptr
#print axioms loop_high
#print axioms retained
#print axioms SplitRun.reserved
#print axioms SplitRun.high_frame
#print axioms next_widths
#print axioms rate_mono
#print axioms next_rate
#print axioms middle_ticks
#print axioms root_ticks
#print axioms budget_step
#print axioms units_step
#print axioms budget_units
#print axioms units_le
#print axioms SplitRun.ticks
#print axioms SplitRun.ticks_actual
#print axioms address_eq
#print axioms free_size
#print axioms address_le
#print axioms operands_le
#print axioms unit_le
#print axioms time_eq
#print axioms body_active
#print axioms finish_active
#print axioms hits_ge
#print axioms loop_active
#print axioms descend_mono
#print axioms next_descend
#print axioms descend_level
#print axioms bottom_descend
#print axioms History.entry
#print axioms History.remainder
#print axioms History.cut
#print axioms Guard.level
#print axioms Guard.advance
#print axioms descend_groups
#print axioms packed_origin
#print axioms root_digit
#print axioms root_digit_lt
#print axioms Output.lookup
#print axioms empty_descend
#print axioms empty_free
#print axioms Output.empty_rows
#print axioms no_cells
#print axioms mem_bank
#print axioms capacity_width
#print axioms capacity_enough
#print axioms subset
#print axioms rate_upper
#print axioms Tests.install_entry
#print axioms Tests.single_valid
#print axioms Tests.located
#print axioms Tests.blank_valid
#print axioms sites
#print axioms run
#print axioms capacity_run
#print axioms breakpoints
#print axioms Round.registers
#print axioms Guard.visit
#print axioms Guard.stable
#print axioms Output.read
#print axioms Output.online
#print axioms Output.ofFn
#print axioms Output.readback_eq
#print axioms Output.online_readback
#print axioms Output.range
#print axioms Output.fit
#print axioms free_eq
#print axioms visits_eq
#print axioms time_formula
#print axioms rates
#print axioms operands
#print axioms time_actual
#print axioms placed
#print axioms spec
#print axioms online_spec
#print axioms Tests.clipped_run
#print axioms Tests.six_from_five
#print axioms Tests.empty_run
#print axioms Tests.zero_run
#print axioms Tests.ordered_run
#print axioms Tests.repeated_site

end CVPRelease.PeelRAM
