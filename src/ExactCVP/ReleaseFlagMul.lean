import ExactCVP.ReleasePivotUse
import ExactCVP.ReleaseGramRebase
import ExactCVP.ReleaseFlagMulGreedy
import ExactCVP.ReleaseFlagMulRepeat

/-!
# Physical right multiplication for the greedy flag reduction

The entry point is `CVPRelease.FlagMul.text`. Register 210 holds m, 211
holds n, and registers 212 through 215 hold x, a, b and d. The three
sources at x, a and b are the packed columns and target, the accumulated
change U, and the new right factor V. Source intervals can overlap.
They start above 257 and end at or below d.

The 72-instruction `basisText` computes column j, coordinate r by reading
x + k*m + r and b + k*n + j, then copies the target. It leaves the next
address in 216. The bridge computes the frontier in 217 and calls
`PivotUse.mulText` for U * V, bringing the total image to 120 instructions.

* `basis_run` and `basis_placed` cover the packed output alone.
* `run` and `placed` use a caller's window. `execute` and `release` choose
  one from the dimensions, destination and original input widths.
* `physical` exposes the machine return, write prefix, frame, clock,
  output values and widths directly. `during` protects sources and
  caller words throughout the actual execution.
* `twice_run` composes two invocations around a physical factor producer.
  `greedy` identifies their joint action with `FlagStep.accumulate` when
  that producer implements the size pass on the updated basis.
* The boundary proofs check signed orientation, adjacent allocations,
  overlapping sources, zero widths, relocation and a second physical call.

The product proofs also cover empty dimensions. No invertibility, rank,
initial zeroing, or prior output-width hypothesis is used.
-/

namespace CVPRelease.FlagMul

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column)
open Edge (FitsTable TableAt RowAt)
open PivotUse
local notation "Mem" => LinftySVP.Algorithm.Memory
local notation "widthOf" => LinftySVP.Algorithm.bits

open LinftySVP.Algorithm renaming State → RamState, Program → Prog, run → ramRun
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {W : Window} {m n x a b d wx wu wv : ℕ} {s u : Mem}
    {X : Data m n} {y : Column m} {U V : Tiny.Change n}

/-- Direct interface at an arbitrary live PC. Each assertion concerns the
same deterministic return and the same number of executed instructions. -/
theorem physical {P : Prog} {r : RamState}
    (l : Layout x a b d m n) (h : Input x a b d X y U V r.mem)
    (hx : GramRAM.Small wx X y) (hu : FitsTable wu U) (hv : FitsTable wv V)
    (live : r.halted = false) (here : At P r.pc (program r.pc)) :
    ∃ z k, ramRun P k r = PMF.pure z ∧ z.pc = r.pc + 120 ∧ z.halted = false ∧
      k ≤ n*(m+n)*(14*n+13) + 12*m + 18*n + 44 ∧
      z.time ≤ r.time + cost m n wx wu wv d.size r.pc.size ∧
      PrefixIn text r.mem k (writes d m n) ∧ WritePrefix P r k (writes d m n) ∧
      SameOutside (writes d m n) r.mem z.mem ∧
      Input x a b d X y U V z.mem ∧
      GramRAM.Packed z.mem d (GramRebase.multiply X V) y ∧
      Stored z.mem (d+(n+1)*m) (U*V) ∧
      z.mem 216 = (d+(n+1)*m : ℕ) ∧ z.mem 217 = (d+(n+1)*m+n*n : ℕ) ∧
      GramRAM.Small (wx+wv+n.size) (GramRebase.multiply X V) y ∧
      FitsTable (wu+wv+n.size) (U*V) ∧
      (∀ i, 240 ≤ i → i < 256 → z.mem i = r.mem i) ∧
      (∀ i, 257 ≤ i → i < d → z.mem i = r.mem i) ∧
      (∀ i ≥ d+(n+1)*m+n*n, z.mem i = r.mem i) ∧
      (Guest.Clean d r.mem → Guest.Clean (d+(n+1)*m+n*n) z.mem) ∧
      (∀ j, ramRun P (k+j) r = ramRun P j z) := by
  obtain ⟨z,k,ret,pc,clock,_,resume⟩ := release l h hx hu hv live here
  have out := ret.placed.result
  exact ⟨z,k,ret.actual,pc,ret.placed.live,ret.bound.trans_eq (ticks_eq ..),clock,
    ret.prefixIn,ret.placed.targets,ret.placed.frame,out.inputs,out.packed,out.stored,
    out.ptr,out.next,out.small,out.fits,out.kept.reserved,out.kept.below,out.kept.above,
    out.clean,resume⟩

-- Executable texts, machine images, and instruction budgets.
#print axioms prepare
#print axioms Columns.kernel
#print axioms Columns.text
#print axioms Copy.text
#print axioms basisText
#print axioms basisProgram
#print axioms bridge
#print axioms suffixText
#print axioms text
#print axioms program
#print axioms twiceText
#print axioms basisTicks
#print axioms ticks

-- Correctness, placement and cost.
#print axioms cell_eq
#print axioms packed_width
#print axioms Columns.run
#print axioms Copy.run
#print axioms basis_run
#print axioms basis_placed
#print axioms bridge_run
#print axioms coinFree
#print axioms program_length
#print axioms ticks_eq
#print axioms mem_writes
#print axioms run
#print axioms placed
#print axioms during
#print axioms execute
#print axioms cost_bound
#print axioms release
#print axioms physical
#print axioms Result.read
#print axioms twice_run
#print axioms greedy

-- Boundary executions.
#print axioms Boundary.orientation
#print axioms Boundary.first_pass
#print axioms Boundary.signed_rectangle
#print axioms Boundary.relocated
#print axioms Boundary.zero_words
#print axioms Boundary.pairText
#print axioms Boundary.two_calls

end CVPRelease.FlagMul

