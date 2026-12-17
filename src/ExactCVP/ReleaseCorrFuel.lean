import ExactCVP.ReleaseCleanList
import ExactCVP.ReleaseDenomRAM
import ExactCVP.ReleaseGridRAM
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleaseWarmTargets
import ExactCVP.ReleaseCorrFuelResources
import ExactCVP.ReleaseCorrFuelPairTest

/-!
# Exact correction fuel on fixed, paid RAM

The 102-instruction `text` expects m and n in 120 and 121, the base of
`Spec.basisFields A` in 130, d in 131 and the positive raw words in
132 and 133. Register 134 is unused. It returns `CleanList.cap` in 126.

* `runs` gives the original composition judgment. `release` chooses the
  memory and tick count before placement. `exact_cap` exposes the live
  execution, measured values, indirect reads and resource bounds.
* Register 220 receives the product. Registers 221, 222 and 223 receive
  the lengths of that product, d and the canonical numerator. Registers
  224 and 225 hold the normalized pair. Only the denominator fields of
  the matrix are read indirectly, in descending order.
* `grid_run` and `grid_placed` take a completed grid with its pointer in
  212 and a zero-based index in 135. `selected_eq` identifies the entry
  of `GridSolve.widths`. `pair_run` and `pair_placed` use a second index
  in 136 and return the two caps in 226 and 126.
* `full_run` and `full_release` include generation of the square grid at
  the first free address in 134. Its previous contents are unrestricted.
  `Full.split` gives the actual GridRAM return and observed pair loads.
* `Boundary` includes relocated executions and checks the empty product,
  shared denominator factors, cancellation, zero depth and equal indices.
-/

namespace CVPRelease.CorrFuel

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add Instr)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open Grid (entryBits)
open DenomRAM (addrLen)
open LinftySVP.Algorithm (space)

variable {m n p d x y : ℕ} {A : Basis m n} {P : Program} {v : State}

/-- Standalone positive-input ABI. The only numeric parameters of the
time and space polynomials are dimensions and bit lengths. The log and
the partial sums of instruction costs refer to exactly the same run. -/
theorem exact_cap (src : 257 < p) (args : Args m n p d x y v.mem)
    (data : WordsAt v.mem p (Spec.basisFields A)) (hx : 0 < x) (hy : 0 < y)
    (live : v.halted = false) (here : At P v.pc (code v.pc)) :
    let q := (x : ℚ) / y
    let w := inputLength A
    let b := x.size + y.size
    let T := timeBudget m n w d.size b (addrLen p) (addrLen v.pc)
    let S := spaceBudget m n w d.size b (addrLen p)
    0 < q ∧ Runs (window m n (entryBits A) p d.size b) text v.mem
      (ticks m n (entryBits A) d.size b) writes (Result A d q) ∧
    ∃ z k, Placed A p d x y q P v z k ∧ run P k v = PMF.pure z ∧
      z.pc = v.pc+102 ∧ z.halted = false ∧
      z.mem 220 = (SquareQuery.common A : ℤ) ∧
      z.mem 221 = ((SquareQuery.common A).size : ℤ) ∧
      z.mem 222 = (d.size : ℤ) ∧ z.mem 223 = (q.num.natAbs.size : ℤ) ∧
      z.mem 224 = q.num ∧ z.mem 225 = (q.den : ℤ) ∧
      z.mem 126 = (CleanList.cap A d q : ℤ) ∧
      PrefixIn text v.mem k writes ∧ SameOutside writes v.mem z.mem ∧
      (∃ log : Edge.Log, log.length = k ∧ Chunks.Follows P v log ∧
        log.filterMap id = reads p A ∧ (log.filterMap id).length = m*n) ∧
      DenomRAM.Billed P v z k ∧ k ≤ 75 + 9*(m*n) + 7*(m*n*w) + 7*d.size + 19*b ∧
      z.time ≤ v.time + T ∧
      GridRAM.WriteBound P v k (tempBudget m n w d.size b (addrLen p)) ∧
      (∀ j ≤ k, ∀ u ∈ (run P j v).support,
        u.halted = false ∧ SameOutside writes v.mem u.mem ∧ Kept v.mem u.mem ∧
        u.time ≤ v.time + T ∧ space u.mem ≤ space v.mem + S ∧
        u.peak ≤ max v.peak (space v.mem + S)) ∧
      ∀ fuel, run P (k+fuel) v = run P fuel z := by
  intro q w b T S
  have pos : 0 < q := by unfold q; positivity
  obtain ⟨z,k,h⟩ := placed_run (q := q) src args data hy rfl live here
  have out := h.result
  have num : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr pos).le
  obtain ⟨log,len,follow,events⟩ := h.transfers
  have cost : k ≤ ticks m n w d.size b := h.cost.trans (ticks_mono (GridRAM.intrinsic A))
  rw [ticks_eq] at cost
  refine ⟨pos,runs src args data hy rfl,z,k,h,h.paid.law,h.pc,h.paid.live,
    out.common.product,out.common.length,out.depth,out.quotient.length,
    out.quotient.num.trans num,out.quotient.den,out.cap,h.paid.prefixIn,h.paid.frame,
    ⟨log,len,follow,events,by rw [events,reads_length]⟩,h.paid.bill,cost,h.time,
    h.temps src live here,?_,h.paid.resume⟩
  intro j hj u hu
  obtain ⟨on,fr,clock,_⟩ := h.prefix_safe j hj u hu
  exact ⟨on,fr,kept fr,clock,h.sparse src live here hj hu⟩

#print axioms text
#print axioms code
#print axioms selectText
#print axioms selectCode
#print axioms fullText
#print axioms fullCode
#print axioms pairText
#print axioms pairCode
#print axioms clean
#print axioms select_clean
#print axioms pair_clean
#print axioms full_clean
#print axioms runs
#print axioms release
#print axioms exact_cap
#print axioms selected_eq
#print axioms grid_run
#print axioms grid_placed
#print axioms pair_run
#print axioms pair_placed
#print axioms full_run
#print axioms full_release
#print axioms Boundary.relocated
#print axioms Boundary.empty
#print axioms Boundary.generated
#print axioms Boundary.two_indices

end CVPRelease.CorrFuel
