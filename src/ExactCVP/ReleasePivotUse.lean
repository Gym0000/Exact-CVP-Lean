import ExactCVP.ReleasePivot
import ExactCVP.ReleaseFlagStep
import ExactCVP.ReleaseGramActual
import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleasePivotUseRelocated

/-!
# Physical use of the signed suffix pivot

The block entry reads the actual cut from 201, n from 200, the active
length from 50 and the C5 matrix pointer from 52. It writes one ordinary
signed row-major square at the address in 202. No address calculation
in the text depends on a host-supplied permutation. Registers 75–99 and
the compiler control cell are scratch. Every other register survives.

* `block_contract` and `block_placed` start at the completion return.
  `placed_from_source` exposes the live intermediate state and both
  spans for the reverse scan, C5 and block writer together.
* `mul_run` and `mul_placed` multiply a rectangle on the right by a
  square. Register 203 gives m, 204 the rectangle, 205 the destination.
  `update_placed` includes building the square. `accumulate` applies
  the same multiplier to a prior integer change of basis.
* `from_source` also scans the suffix. `full_run` and `full_placed`
  add denominator clearing from the public fraction fields after the
  two dimensions. The suffix and fields are the only high-memory inputs.
  `Packed.release` supplies a dimension-based layout and a polynomial
  price. `Result.unscale` reads the rational update back using 220.
* `Boundary.signed_rectangle`, `Boundary.relocated` and `Boundary.empty`
  check signed data, the two index orders, both identity regions,
  singleton normalization, arbitrary incoming clocks and zero rows.

All lengths are runtime registers. Tick budgets are upper bounds.
The prefix, deterministic return, time and frame refer to the same
actual step count in the supplied caller.
-/

namespace CVPRelease.PivotUse

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
local notation "widthOf" => LinftySVP.Algorithm.bits
local notation "Mem" => LinftySVP.Algorithm.Memory
open Edge (FitsTable TableAt)

open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion (Layout Ports magnitude requiredWidth)
open Pivot (active input pivot readPivot)
open LinftySVP.Algorithm renaming State → RamState, Program → Prog, run → ramRun
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

def blockProgram (pc : ℕ) : Prog := fragment ctl (lowered blockText) pc
def sourceProgram (pc : ℕ) : Prog := fragment ctl (lowered sourceText) pc
def mulProgram (pc : ℕ) : Prog := fragment ctl (lowered mulText) pc
def applyProgram (pc : ℕ) : Prog := fragment ctl (lowered applyText) pc
def fromSourceProgram (pc : ℕ) : Prog := fragment ctl (lowered fromSourceText) pc
def fullProgram (pc : ℕ) : Prog := fragment ctl (lowered fullText) pc

variable {W : Window} {p q d n w : ℕ} {i : Fin n} {z : Fin (n-i.val) → ℤ}
    {l : Layout W (active z)} {s : Mem}

/-- The caller can use either the physical view at entry or the exact
mathematical pivot. Both equalities hold at every row-major address,
including the prefix and the unmaterialized tail of the input. -/
theorem block_contract (lay : BlockLayout l p n) (h : Header p i s)
    (port : Ports l (input z) s) (st : Stored s l.mat (C5.completion (input z)))
    (hz : z ≠ 0) (wide : pivotWidth z ≤ (W.env 0).width) :
    Runs W blockText s (39*n*n + 9*n + 7) (area p n n) (fun u =>
      SameOutside (area p n n) s u ∧ Materialized l p u ∧
      Stored u p (FlagStep.block i (readPivot (n-i.val) s)) ∧
      ∀ r j : Fin n, u (p + r.val*n + j.val) = FlagStep.block i (pivot z) r j) ∧
    ∃ u k, Edge.ExactRun W blockText s u k (area p n n) ∧ k ≤ 39*n*n + 9*n + 7 ∧
      PrefixIn blockText s k (area p n n) ∧ Materialized l p u := by
  rw [← block_ticks]
  have path := block_run lay h port st hz wide
  constructor
  · apply path.result
    intro u fr result
    rw [Pivot.readPivot_eq port st]
    exact ⟨fr,result,result.stored,result.stored⟩
  · obtain ⟨u,k,steps,bound,result,fr,pre⟩ := path
    exact ⟨u,k,⟨steps,fr,pre⟩,bound,pre,result⟩

/-- The same square may be used again as the right operand without a
second C5 call. Only the two input matrices are read in high memory. -/
theorem accumulate {U : Tiny.Change n} (lay : MulLayout W q p d n n)
    (h : MulHeader q p d n n s) (prior : Stored s q U)
    (material : Materialized l p s) (hu : IsUnit U.det)
    (small : FitsTable w U) (wide : productWidth n w (pivotWidth z) ≤ (W.env 0).width) :
    let C := FlagStep.block i (pivot z)
    Runs W mulText s (mulTicks n n) (area d n n) (fun u =>
      Stored u d (U*C) ∧ Stored u p C ∧ Stored u q U ∧ IsUnit (U*C).det ∧
      ∀ x, Tiny.push (U*C) x = Tiny.push U (Tiny.push C x)) := by
  intro C
  apply (mul_run (X := U) (C := C) lay ⟨h,prior,material.stored⟩ small material.fits wide).result
  intro u _ out
  refine ⟨out.stored,out.factors.right,out.factors.left,?_,?_⟩
  · rw [Matrix.det_mul]
    exact hu.mul material.unit
  · intro x
    rw [Tiny.push_eq,Tiny.push_eq,Tiny.push_eq,Matrix.mulVec_mulVec]

-- Fixed texts and their relocatable machine images.
#print axioms blockText
#print axioms sourceText
#print axioms mulText
#print axioms applyText
#print axioms fromSourceText
#print axioms fullText
#print axioms blockProgram
#print axioms sourceProgram
#print axioms mulProgram
#print axioms applyProgram
#print axioms fromSourceProgram
#print axioms fullProgram
#print axioms block_coinFree
#print axioms source_coinFree
#print axioms mul_coinFree
#print axioms apply_coinFree
#print axioms fromSource_coinFree
#print axioms full_coinFree

-- Readout, widths, loop invariants and public execution contracts.
#print axioms view
#print axioms completion_width
#print axioms Grid.run
#print axioms Read.run
#print axioms block_value
#print axioms block_width
#print axioms block_run
#print axioms block_contract
#print axioms block_placed
#print axioms source_run
#print axioms source_placed
#print axioms placed_from_source
#print axioms mul_run
#print axioms mul_placed
#print axioms accumulate
#print axioms apply_run
#print axioms update_run
#print axioms update_placed
#print axioms from_source
#print axioms prepared_run
#print axioms full_run
#print axioms full_placed
#print axioms Packed.release
#print axioms Result.unscale
#print axioms Boundary.signed_rectangle
#print axioms Boundary.relocated
#print axioms Boundary.empty

end CVPRelease.PivotUse
