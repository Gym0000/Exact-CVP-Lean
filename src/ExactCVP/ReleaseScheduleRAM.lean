import ExactCVP.ReleaseFullTile
import ExactCVP.ReleaseSplit
import ExactCVP.ReleaseChunks
import ExactCVP.ReleaseSignedPrice
import ExactCVP.ReleaseScheduleRAMPrefix
import ExactCVP.ReleaseScheduleRAMCarry

/-!
# Physical control of the rectangular block schedule

The three immutable images are `prologueCode`, `headerCode` and `epilogueCode`.
Their source texts are `prologue`, `header`, and `epilogue`.

* The prologue saves 100–104 and 108–110 in 130–137, clears 141, and
  initializes 150–156 to U, 0, A, B, C, B*C, U. The three counts A, B, C
  are ceiling divisions. The remaining words 157–159 are untouched.
* At a positive test, the header splits 151 first by B*C and then splits
  the remainder by C. The same ID goes to 105–107 and 138–140.
* The epilogue copies 220 to 111, increments 151 and decrements 150.
  Both visit fragments preserve all five incumbent words.

`prologue_runs`, `header_runs` and `epilogue_runs` give the composable library
judgments. The physical theorems below accept a fixed image at any live PC.
`Return.control` exposes the common path, clock, width and prefix guarantees.
`Return.at_tick` gives the exact PC and bounds changed words at each prefix.
`sequence` constructs all control returns from local rules for the external
gaps. `traversal` proves the order of any compatible chain. The time bound
in `solver_traversal` uses the actual frontier from each signed return.
The scalar proofs require no table contents, clean tail, or incoming peak
bound. `header_input` and `after_solver` transport the heap data separately.
-/

namespace CVPRelease.ScheduleRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LinkedBounds
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FullTile (Locations)
open Split (BlockId schedule)

variable {a b c d T i f B n : ℕ} {l : Locations} {H : Program} {s t : State}
  {m : Memory} {os : Ops} {E : Finset ℕ}

/-- Specialize one return to both library and physical semantics. The exact
clock sum uses the physical memory at each executed instruction. -/
theorem Return.control (r : Return H os B n E s t) :
    Runs (window B) (block os) s.mem n E (fun u => u = t.mem) ∧
    Adaptive.Move H E (budget n B) s t ⟨n,t.time-s.time⟩ ∧
    run H n s = PMF.pure t ∧ t.pc = s.pc+n ∧ t.halted = false ∧
    t.time = s.time + Clear.blockCharge os s.mem ∧
    t.time ≤ s.time + (28 + (B+12)^2)*n ∧
    PrefixBounds H s n 258 (B+11) ∧ PrefixIn (block os) s.mem n E ∧
    WritePrefix H s n E ∧ SameOutside E s.mem t.mem ∧
    ∀ j ≤ n, ∀ z ∈ (run H j s).support, SameOutside E s.mem z.mem :=
  ⟨r.library,r.elapsed,r.run_eq,r.next,r.live,r.clock,r.paid,r.bounds,r.written,
    r.prefix_writes,r.frame,fun _ hj _ hz => r.prefix_frame hj hz⟩

/-- Recover the natural pointer from the integer register invariant alone. -/
theorem Active.of_registers (consts : Constants a b c T m) (pos : 0 < m 150)
    (nn : 0 ≤ m 151) (sum : m 150 + m 151 = m 156) :
    Active a b c T (m 151).toNat m := by
  rw [consts.total] at sum
  exact ⟨⟨consts,(Int.toNat_of_nonneg nn).symm,by omega,by omega⟩,pos⟩

theorem prologue_physical (h : Positive a b c T) (x : Inputs l a b c d T s.mem)
    (live : s.halted = false) (pl : Guest.Placed H s.pc prologueCode) :
    ∃ t, Return H prologueOps (prologueWidth l a b c d T) 24 prologueWrites s t ∧
      Started l a b c d T t.mem ∧ Remaining t.mem (schedule a b c T) ∧
      t.mem 150 = ((schedule a b c T).length : ℤ) ∧ t.mem 151 = 0 ∧
      t.mem 141 = 0 ∧ (∀ j, 142 ≤ j → j ≤ 145 → t.mem j = s.mem j) ∧
      t.mem 111 = s.mem 111 ∧ WellFormed t := by
  rw [← prologue_image s.pc] at pl
  obtain ⟨t,r,start⟩ := prologue_placed h x live pl
  exact ⟨t,r,start,start.full,start.full.length,start.active.cur.next,start.empty,
    fun j lo hi => r.frame j (by rw [mem_prologueWrites]; omega),r.frame 111 (by decide),
    (r.well_peak (by decide)).1⟩

/-- Raw word interface at the branch target. The program obtains its
index from 151. Matching input descriptors are required only for the handoff. -/
theorem header_physical (h : Positive a b c T) (x : Inputs l a b c d T s.mem)
    (consts : Constants a b c T s.mem) (pos : 0 < s.mem 150) (nn : 0 ≤ s.mem 151)
    (sum : s.mem 150 + s.mem 151 = s.mem 156)
    (live : s.halted = false) (pl : Guest.Placed H s.pc headerCode) :
    let i := (s.mem 151).toNat
    ∃ t, ∃ g : BlockId a b c T, Return H headerOps (indexWidth a b c) 8 headerWrites s t ∧
      Visit i g t.mem ∧ (schedule a b c T)[i]? = some g ∧
      FullTile.Descriptors l d g t.mem ∧ Protected s.mem t.mem ∧
      0 < t.mem 150 ∧ t.mem 150 + t.mem 151 = (count a b c T : ℤ) ∧
      t.mem 111 = s.mem 111 ∧ WellFormed t := by
  intro i
  rw [← header_image s.pc] at pl
  have act := Active.of_registers consts pos nn sum
  obtain ⟨t,g,r,out,atIndex,desc,positive,balance,_⟩ := header_handoff h act x live pl
  exact ⟨t,g,r,out,atIndex,desc,header_protected r.frame,positive,balance,r.frame 111 (by decide),
    (r.well_peak (by decide)).1⟩

/-- No assumption about the old workspace, the previous contents of 111
or the outcome of the external solver enters the scalar advance proof. -/
theorem epilogue_physical (h : Positive a b c T) (act : Active a b c T i s.mem)
    (free : s.mem 220 = (f : ℤ)) (live : s.halted = false)
    (pl : Guest.Placed H s.pc epilogueCode) :
    ∃ t, Return H epilogueOps (epilogueWidth a b c f) 5 epilogueWrites s t ∧
      Advanced a b c T i f s.mem t.mem ∧ Protected s.mem t.mem ∧
      Remaining t.mem ((schedule a b c T).drop (i+1)) ∧
      t.mem 111 = s.mem 220 ∧ t.mem 151 = s.mem 151+1 ∧ t.mem 150 = s.mem 150-1 ∧
      t.mem 150 + t.mem 151 = (count a b c T : ℤ) ∧
      (t.mem 150 = 0 ↔ i+1 = count a b c T) ∧ WellFormed t := by
  rw [← epilogue_image s.pc] at pl
  obtain ⟨t,r,out⟩ := epilogue_placed h act free live pl
  exact ⟨t,r,out,epilogue_protected r.frame,out.tail (act.split h),out.copied,out.inc,
    out.dec,out.balance,out.done_iff,(r.well_peak (by decide)).1⟩

#print axioms prologue
#print axioms header
#print axioms epilogue
#print axioms prologueCode
#print axioms headerCode
#print axioms epilogueCode
#print axioms count
#print axioms unrank
#print axioms totalBudget
#print axioms enumeration
#print axioms prologue_runs
#print axioms header_runs
#print axioms epilogue_runs
#print axioms Return.control
#print axioms Return.at_tick
#print axioms prologue_physical
#print axioms header_physical
#print axioms epilogue_physical
#print axioms header_handoff
#print axioms header_input
#print axioms signed_return
#print axioms after_solver
#print axioms sequence
#print axioms traversal
#print axioms traversal_paid
#print axioms solver_traversal
#print axioms placed_addresses
#print axioms Boundary.carries
#print axioms Boundary.huge_header
#print axioms Boundary.single
#print axioms Boundary.physical_carry

end CVPRelease.ScheduleRAM
