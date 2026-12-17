import ExactCVP.ReleaseIntegerTable
import ExactCVP.ReleaseTicket
import ExactCVP.ReleaseLookup
import ExactCVP.ReleaseDraw
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleasePickTicketAccess
import ExactCVP.ReleasePickTicketBoundary

/-!
# Physical bounded ticket selection

`pickText` is one coin-free 74-instruction returning fragment. Register 210
holds the inclusive array base, 211 the row count, 212 the attempt limit,
213 the first tagged bit address and 214 the fallback row. Register 215
returns the zero-based row. Register 216 is one exactly on exhaustion.
Only 20–27, 200–204, 215–216 and control cell 256 may change.

* `pick_runs` accepts a caller window. `draw_runs` prices the inputs directly.
  The fallback has type `Fin n`, which also certifies that the array is nonempty.
* `pick_path`, `pick_placed` and `execution` certify the exact physical return.
  `Execution.first` and `Execution.exhausted` specialize the ordered load trace.
  `Result.on_success` gives the selected half-open interval and positive mass.
* `suffix_runs` and `integer_after_prefix` connect the return to the executable
  suffix and integer-table specifications. `build_then_pick` is a separate
  optional first call that starts from raw resident weights in RAM.
* The caller supplies the tagged flat tape. No random instruction or
  implicit generation of bits occurs in this fragment.

Compile the files with suffixes Text, Pack, Size, Prepare, Guard, Search,
Cost, Loop, Runs, Placed, Relocate, Space, Access, Suffix, Build, Zero,
Boundary and finally this file.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.PickTicket

open Weights.Pure (total firstAccepted drawBits word)
variable {n base src r T : ℕ} {w : Window} {m u : Memory}
  {A : Fin n → ℕ} {i₀ : Fin n} {x : Weights.FlatTape (total A) r}
variable {P : Program} {s z v : State}

/-- The standalone contract only excludes overlap of occupied input cells with
the actual write set. Either read-only range can be low or end at the limit. -/
theorem draw_runs (pos : 0 < total A) (e : Entry m base src A i₀ x)
    (array : ∀ i < n, base+i ∉ writes)
    (tape : ∀ j < r * Nat.clog 2 (total A), src+j ∉ writes) :
    Runs (window base n src r (total A)) pickText m
      (41 + 7 * Nat.clog 2 (total A) + r * (9 * Nat.clog 2 (total A) + 16) + 13 * Nat.log 2 n)
      writes (fun u =>
        u 215 = ((drawBits A i₀ x).val : ℤ) ∧
        u 216 = ((firstAccepted (total A) (Weights.blocks x)).isNone.toNat : ℤ) ∧
        (u 216 = 1 ↔ ∀ j : Fin r, total A ≤ word (Weights.blocks x j)) ∧
        Entry u base src A i₀ x) := by
  have b : Bounds (window base n src r (total A)) base n src r (total A) :=
    ⟨lt_of_lt_of_le (by decide : 256 < 258) (le_max_left ..), array, tape,
      (le_max_left ..).trans (le_max_right ..), (le_max_right ..).trans (le_max_right ..),
      le_max_left .., le_max_right ..⟩
  rw [← budget_eq]
  exact (pick_runs pos b e).result fun _ _ out =>
    ⟨out.answer, out.status, out.exhausted, out.toEntry⟩

/-- Machine execution at an arbitrary caller PC. The result, exact clock,
access order, price sum, space and prefix guarantees all use the same path.
There are no hypotheses on old scratch, clock or peak values. -/
theorem execution (pos : 0 < total A) (b : Bounds w base n src r (total A))
    (e : Entry s.mem base src A i₀ x) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered pickText) s.pc)) :
    ∃ z, Execution w P s z base src A i₀ x ∧
      run P (ticks A x) s = PMF.pure z ∧ z.pc = s.pc + 74 ∧ z.halted = false ∧
      z.mem 215 = ((drawBits A i₀ x).val : ℤ) ∧
      z.mem 216 = ((firstAccepted (total A) (Weights.blocks x)).isNone.toNat : ℤ) ∧
      SameOutside writes s.mem z.mem ∧ PrefixIn pickText s.mem (ticks A x) writes ∧
      WritePrefix P s (ticks A x) writes ∧
      (∀ j ≤ ticks A x, ∀ v ∈ (run P j s).support,
        SameOutside writes s.mem v.mem ∧ Entry v.mem base src A i₀ x ∧
        ∀ a, 220 ≤ a → a < 240 → v.mem a = s.mem a) ∧
      Ticket.Executed P writes s (ticks A x) (reads base src A x) ∧
      (reads base src A x).length ≤ 1 + r * Nat.clog 2 (total A) + (Nat.log 2 n + 1) ∧
      LinkedBounds.PrefixBounds P s (ticks A x) w.hi (dataWidth w) ∧
      (∃ q ops, GaussRAM.PriceTrace P s z (ticks A x) q ops ∧
        z.time = s.time + ∑ j ∈ Finset.range (ticks A x), instructionCost (q j).mem (ops j)) ∧
      z.peak ≤ max s.peak (space s.mem + 16 * (dataWidth w + 11)) ∧
      z.time ≤ s.time + unitCost w (s.pc+74) * ticks A x ∧
      z.time ≤ s.time + unitCost w (s.pc+74) * budget n (total A) r ∧
      ticks A x ≤ budget n (total A) r ∧
      budget n (total A) r ≤ 48 * (r+1) * (Nat.log 2 (total A) + 1) + 13 * Nat.log 2 n := by
  obtain ⟨z, f⟩ := pick_placed pos b e live code
  obtain ⟨prices, actual, limit⟩ := f.charge
  exact ⟨z, f, f.toPlaced.returned, f.pc, f.live, f.result.answer, f.result.status,
    f.toPlaced.frame, f.toPlaced.prefixIn, f.toPlaced.trace.writes,
    fun _ hj _ hv => ⟨f.toPlaced.during hj hv, f.resident hj hv⟩,
    f.toPlaced.trace, reads_length .., f.priced.bounds, prices, f.peak, actual, limit,
    f.steps, budget_log ..⟩

-- Executable components and reference semantics.
#print axioms Setup.sizeText
#print axioms Draw.packText
#print axioms Ticket.search
#print axioms fetchTotal
#print axioms startTape
#print axioms prepare
#print axioms compareWord
#print axioms advance
#print axioms handoff
#print axioms publish
#print axioms accept
#print axioms branch
#print axioms trial
#print axioms attempts
#print axioms pickText
#print axioms install
#print axioms buildText
#print axioms buildThenPick
#print axioms image
#print axioms used
#print axioms stream
#print axioms Weights.Pure.drawBits
#print axioms Suffix.drawIndex
#print axioms IntegerTable.build
#print axioms IntegerTable.drawStatus

-- Machine theorems, costs, exact traces and boundary executions.
#print axioms text_size
#print axioms clean
#print axioms build_size
#print axioms build_clean
#print axioms unitCost_eq
#print axioms searchReads_bound
#print axioms Execution.no_write
#print axioms mem_writes
#print axioms writes_card
#print axioms pick_path
#print axioms pick_prefix
#print axioms pick_runs
#print axioms draw_runs
#print axioms pick_placed
#print axioms execution
#print axioms budget_eq
#print axioms budget_log
#print axioms window_width_le
#print axioms reads_addresses
#print axioms Execution.first
#print axioms Execution.exhausted
#print axioms Execution.table_reads
#print axioms Execution.resume
#print axioms Result.on_success
#print axioms Result.on_exhaustion
#print axioms Table.again
#print axioms suffix_runs
#print axioms after_prefix
#print axioms integer_after_prefix
#print axioms build_then_pick
#print axioms build_then_placed
#print axioms unit_total
#print axioms no_attempts
#print axioms Boundary.empty_failure
#print axioms Boundary.empty_success
#print axioms Boundary.timeout
#print axioms Boundary.power_of_two
#print axioms Boundary.plateau

end CVPRelease.PickTicket
