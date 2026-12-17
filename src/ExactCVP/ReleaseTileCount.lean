import ExactCVP.ReleaseBudgetGate
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleaseSplit
import ExactCVP.ReleaseTileCountDraw
import ExactCVP.ReleaseTileCountRecords
import ExactCVP.ReleaseTileCountFrame
import ExactCVP.ReleaseTileCountPlacementTests

/-!
# A physical group counter for the CVP release budget gate

* `counter` is 36 fixed instructions. It computes the side by division
  and doubling, reads successive pairs from the address in 207, and
  makes one final indirect store at the address in 206.
* `counter_run`, `counter_schedules` and `counter_placed` are the standalone
  interfaces. The last includes protection at every intermediate clock.
* `counts` and `withCounter_run` instantiate the supplied BudgetGate API.
  `program` is the resulting 89-instruction text. `correct` retains its
  actual output word and exact decisions on the same execution.
* `reject_correct` requires only the request and a bank window. `draw_correct`
  specializes to the selected geometric labels and the dense price test.
* `Tests.overlap` and `Tests.dirty_rejection` place the code between caller
  instructions with explicit initial memories and nonzero entry clocks.

The proof uses `total` and `scheduleCount` as mathematical specifications.
Only the raw cardinalities, the two addresses and the group count augment
the request. Scratch and compiler control may have arbitrary initial values.
-/

namespace CVPRelease.TileCount

open CVP.BlockSearch BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {w : Window} {d : Request} {m : Memory} {b p base : ℕ} {xs : Rows}

/-- Same-run statement for the entire program. The stored count agrees
both with the scheduled lengths and with all supported transcript lengths.
On the first rejection the address, length and contents of the stream
are unconstrained and the footprint reduces to that of the gates. -/
theorem correct (r : Room w d.n (allowance d.pass b)) (fit : d.Fits b)
    (i : d.AtInput m) (stream : d.pass = true → Stream w b m p base xs) :
    let t := scheduleCount d.n d.v xs
    Certificate w program m d.n (allowance d.pass b) (accessEnd d.pass p base xs.length)
      (programFuel d.pass d.n xs.length) (domain d.pass p) (fun z =>
        Report d p t m z ∧
        (z 210 = 1 ↔ d.total ≤ d.cap) ∧
        (z 211 = 1 ↔ d.total + d.price*t ≤ d.cap) ∧
        (d.pass = true → z p = (t : ℤ) ∧
          (∀ a, base ≤ a → a < base + 2*xs.length → a ≠ p → z a = m a) ∧
          ∀ Z τ lengths, List.Forall₂ (RecordLength d.n d.v Z τ) xs lengths →
            z p = (lengths.sum : ℤ))) := by
  intro t
  have path := program_correct r fit i stream
  rw [total_schedules] at path
  apply path.result
  intro z fr out
  refine ⟨out, out.toResult.exact.1, out.toResult.exact.2.1, ?_⟩
  intro ok
  have stored := (out.stored ok).word
  refine ⟨stored, ?_, fun _ _ _ h => (schedules_records h) ▸ stored⟩
  intro a lo hi ne
  have free : a ∉ writes :=
    fun h => Finset.disjoint_left.mp (stream ok).free h (mem_rg.mpr ⟨lo, hi⟩)
  apply fr
  rw [domain, ite_eq_left ok, Finset.mem_union, footprint, Finset.mem_union, Finset.mem_singleton]
  exact fun h => h.elim free (fun sub => sub.elim (fun hs => free (scratch_sub hs)) ne)

#print axioms counter
#print axioms program
#print axioms counter_clean
#print axioms program_clean
#print axioms counter_size
#print axioms program_size
#print axioms fuel_linear
#print axioms programFuel_linear
#print axioms total_lt
#print axioms total_schedules
#print axioms counter_run
#print axioms counter_placed
#print axioms counter_records
#print axioms counts
#print axioms withCounter_run
#print axioms program_correct
#print axioms reject_correct
#print axioms draw_counts
#print axioms draw_correct
#print axioms correct
#print axioms Tests.overlap
#print axioms Tests.dirty_rejection

end CVPRelease.TileCount
