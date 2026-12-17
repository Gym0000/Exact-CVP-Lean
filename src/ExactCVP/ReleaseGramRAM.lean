import ExactCVP.ReleaseGramCore
import ExactCVP.ReleaseEdge
import ExactCVP.ReleaseOutStream
import ExactCVP.ReleaseGramRAMPhysical
import ExactCVP.ReleaseGramRAMTests

/-!
# Signed fraction-free Gram updates on LinftySVP RAM

## One column

* `dotText` reads m, pivot base and original base from 210–212. It puts
  the signed dot product in 220 in 10*m+6 ticks. Read buffers may overlap.
* `projectText` also reads the residual base, d and e from 213–215.
  It computes the dot, then overwrites just the residual with
  `GramCore.project`, using signed Euclidean division in 23*m+11 total
  ticks. Only the residual must be disjoint from both read buffers.
  Both texts preserve 210–219 throughout and use 20–24 and 256 as scratch.
* `diagonalText` copies the first dot to 215 as well as 220 in 10*m+7 ticks.
* `project_exact` certifies the exact Steps, SameOutside and PrefixIn.
  `project_runs` and `dot_runs` are Compose.Runs interfaces. Use
  `project_placed`, `dot_placed` and `project_split` inside arbitrary
  caller text. `Placed.log_cost` expands the price for any covering limit.
* `project_from_memory_placed` and `dot_from_memory_placed` choose a
  window from just the endpoint addresses and the input bit bound w.
  The dot needs at most 2*w+m.size magnitude bits and the updated
  residual at most 3*w+m.size+1. The charge includes code addresses.
* `project_accesses` and `project_indirect_safe` describe every indirect
  transfer in the actual host, using the entry values for every read.
* `signed_overlap_runs` checks a partially shared pair of inputs and
  negative nonexact division. `empty_runs` includes three coincident bases.

## Contiguous columns and target

* `batch_runs` repeats the projection for a contiguous batch of pairs
  whose count is in register 216. The two moving pointers are restored
  on return. A diagonal dot can supply the wider value of e.
* `stage_runs` executes one `GramCore.step`. The two arrays each include
  the target as the final column. The pointers in 211 and 212 select the
  residual and original pivot, and 216 counts remaining pivots. On return
  both pointers have advanced, 214 is the new denominator and 216 has
  decreased by one. `gram_runs` repeats this for all pivots.
* `full_runs` and `full_placed` start from the original table alone.
  Register 210 holds m, 211 the destination, 212 the source, and 216
  the number n of basis columns. The two (n+1)*m intervals are disjoint.
  `GramResult.read` gives the fields of `GramCore.run A t n` in memory.
  `full_rate` gives the exact ticks. `cutWidth` is a conservative iterated
  numerator bound. `full_of_cuts` accepts alternative intermediate bounds.
  `two_pivots` checks a complete call starting with arbitrary output memory.
-/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun

open Edge (rowView RegionFits)
variable {W : Window} {s u : Mem} {p q r m w k : ℕ} {v x y : Column m} {d e l : ℤ}

/-- Interpret the resident words directly, with no logical vectors or
assumptions about memory outside the input intervals and six registers. -/
theorem project_from_memory (lay : Layout W p q r m)
    (dim : s 210 = (m : ℤ)) (pivot : s 211 = (p : ℤ)) (original : s 212 = (q : ℤ))
    (residual : s 213 = (r : ℤ)) (pos : 0 < s 214)
    (hd : ramBits (s 214) ≤ w) (he : ramBits (s 215) ≤ w)
    (hv : RegionFits s p m w) (hx : RegionFits s q m w) (hy : RegionFits s r m w)
    (width : 3*w ≤ W.width) :
    Runs W projectText s (projectTicks m) (projectWrites r m)
      (Result s p q r w (s 214) (s 215) (rowView s p m) (rowView s q m) (rowView s r m)) :=
  project_runs lay ⟨⟨dim, pivot, original, fun _ => rfl, fun _ => rfl⟩, residual, rfl, rfl,
    fun _ => rfl⟩ pos hd he (fun i => hv _ i.isLt) (fun i => hx _ i.isLt)
    (fun i => hy _ i.isLt) width

theorem dot_from_memory (lay : DotLayout W p q m)
    (dim : s 210 = (m : ℤ)) (pivot : s 211 = (p : ℤ)) (original : s 212 = (q : ℤ))
    (hv : RegionFits s p m w) (hx : RegionFits s q m w) (width : 2*w ≤ W.width) :
    Runs W dotText s (dotTicks m) dotWrites
      (DotResult s p q w (rowView s p m) (rowView s q m)) :=
  dot_runs lay ⟨dim, pivot, original, fun _ => rfl, fun _ => rfl⟩
    (fun i => hv _ i.isLt) (fun i => hx _ i.isLt) width

#print axioms dotText
#print axioms blendText
#print axioms projectText
#print axioms diagonalText
#print axioms batchText
#print axioms stageText
#print axioms gramText
#print axioms copyText
#print axioms fullText
#print axioms dotProgram
#print axioms projectProgram
#print axioms diagonalProgram
#print axioms batchProgram
#print axioms stageProgram
#print axioms gramProgram
#print axioms fullProgram
#print axioms dot_exact
#print axioms project_exact
#print axioms dot_runs
#print axioms project_runs
#print axioms project_runs_wide
#print axioms dot_placed
#print axioms project_placed
#print axioms project_split
#print axioms diagonal_runs
#print axioms diagonal_placed
#print axioms project_from_memory
#print axioms dot_from_memory
#print axioms project_from_memory_placed
#print axioms dot_from_memory_placed
#print axioms project_accesses
#print axioms project_indirect_safe
#print axioms batch_runs
#print axioms batch_placed
#print axioms stage_runs
#print axioms stage_placed
#print axioms gram_runs
#print axioms gram_placed
#print axioms full_runs
#print axioms full_placed
#print axioms empty_runs
#print axioms self_dot_runs
#print axioms zero_dot_runs
#print axioms signed_overlap_runs
#print axioms zero_scale_runs
#print axioms self_project_runs
#print axioms no_pivots
#print axioms two_pivots

end CVPRelease.GramRAM
