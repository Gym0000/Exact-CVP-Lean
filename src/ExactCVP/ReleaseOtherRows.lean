import ExactCVP.ReleaseLabelMaterial
import ExactCVP.ReleaseOtherRowsPairedTest

/-!
# Physical V' rows for one dense orientation

`rowsText` occupies 76 instructions and returns to the next PC. It traverses
the other list in increasing occurrence order. For each occurrence it fills
one reusable n-word scratch vector with twice the row plus the shift, runs
`MatVec.imageText` directly into the destination row, and subtracts twice the
second target in place. Each coordinate loop runs from high to low. The input
vectors remain available for decoding, including repeated occurrences.

## Calling convention

* 210, 211 and 212 hold m, n and the cleared matrix base. Cell 223 holds h's base.
* 215 holds the work vector base. Cells 217, 218, 219 and 220 hold the base of
  Y, the base of the second vector, the result base and v.
* 213, 214 and 216 are assigned by the code for MatVec. It also uses 20–29,
  200 and 202. Cells 231–238 hold one, the countdown, forward index, source
  row pointer, two arithmetic operands, store pointer and coordinate countdown.
  Structured control uses 256. The standalone program preserves 240–255.
* Payloads consist of ordinary signed integer words. The matrix, Y and result
  are row-major with strides n, n and m. Ends are exclusive. Input regions
  may overlap. The work vector and result must avoid one another and all four
  inputs. Neither these destinations nor the low scratch cells need initialization.
  There is no descriptor for the first target or the denominator.

## Costs

For A equal to the bit length of the larger of the memory and PC ceilings,
and w magnitude bits per signed input, the price per tick is at most
`1 + 3*A + (3*(w+2)+A+3)^2`. The exact number of ticks is
`7 + v*(25 + 12*n + m*(10*n+27))`. The write frame has 24 low words
including compiler control, n temporary words and v*m output words.

## Interfaces

* `contract` links the exact run, universal prefix writes, arbitrary placement,
  charged time, operand bounds and observed traffic to one return state.
  `Result.at_index` gives the source and destination equations.
* `rows_run`, `rows_placed`, `packed_placed` and `from_memory` give separate
  compositional, placed, flat-word and memory-only interfaces.
* `Execution.lift_at`, `Execution.dot_at`, `Execution.image_at` and
  `Execution.correct_at` specify actual effective addresses and signed values.
  `stage_order` and `store_order` describe dependency and occurrence order.
* `three_placed` keeps earlier midpoint and difference tables throughout.
  `prepared_placed` interprets either translate at the original scale.
  `pipeline_placed` additionally verifies a consecutive call after LabelMaterial.
  Its initial 146 instructions use LabelMaterial's own scratch convention.
* `empty`, `no_columns`, `no_rows` and `both_zero` cover zero sizes. Concrete
  tests include signed duplicates, dirty memory, an alias of read-only inputs,
  a nonzero PC and preservation of earlier products.
-/

namespace CVPRelease.OtherRows

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)

variable {W : Window} {b : Bases} {s z : Memory} {v m n w : ℕ}
  {C : Twice.Cleared m n} {Y : IntTable v n} {h : Fin n → ℤ}

variable {P : Program} {t : State} {H L : ℕ}

/-- The compositional witness ends in the very same memory as the placed
execution. All input preservation, signed accesses and costs in Execution
refer to the enclosing caller's supported states at the indicated ticks. -/
theorem contract (l : Layout (window H w) b v m n) (d : Entry b C Y h t.mem)
    (a : Bounds w C Y h) (live : t.halted = false)
    (code : At P t.pc (rowsProgram t.pc)) (limit : t.pc+76 ≤ L) :
    ∃ z, Execution (window H w) L P t z b C Y h ∧
      ExactRun (window H w) rowsText t.mem z.mem (ticks v m n) (writes b v m n) ∧
      Runs (window H w) rowsText t.mem (ticks v m n) (writes b v m n)
        (fun y => y = z.mem ∧ Result b C Y h y ∧ SameOutside (writes b v m n) t.mem y) ∧
      PrefixIn rowsText t.mem (ticks v m n) (writes b v m n) ∧
      (∀ (i : Fin v) (j : Fin m), bits (z.mem (b.out+i.val*m+j.val)) ≤ MatVec.sumWidth (w+2) n+1) ∧
      Traffic (schedule b C Y h) (v*(2*n+m*(2*n+2))) (v*(n+2*m)) ∧
      z.time ≤ t.time + bitCost H L v m n w ∧
      z.time ≤ t.time + (v+1) * (unitCost H L w * (25 + 12*n + m*(10*n+27))) := by
  obtain ⟨y, path, res, obs⟩ := rows_exact l d a le_rfl
  obtain ⟨z, ret, eq⟩ := LabelMaterial.placed (post := fun u => u = y) path rfl live code limit
  subst y
  have ex : Execution (window H w) L P t z b C Y h :=
    ⟨ret, res, path.frame, obs P t rfl live code,
      fun k hk x hx => d.keep l (ret.frame k hk x hx),
      fun k hk x hx => preserved l (ret.frame k hk x hx)⟩
  have price := ex.time
  rw [cost_eq] at price
  exact ⟨z, ex, path, path.runs ⟨rfl, res, path.frame⟩, path.writes, res.widths a,
    traffic .., price, price.trans (Nat.add_le_add_left (cost_le ..) _)⟩

#print axioms rowsText
#print axioms rowsProgram
#print axioms pipelineText
#print axioms pipelineProgram
#print axioms values
#print axioms ticks
#print axioms clean
#print axioms size
#print axioms length
#print axioms rate
#print axioms writes_card
#print axioms rows_exact
#print axioms rows_run
#print axioms rows_placed
#print axioms rows_bit_cost
#print axioms contract
#print axioms packed_placed
#print axioms from_memory
#print axioms three_placed
#print axioms pipeline_placed
#print axioms prepared_placed
#print axioms Execution.lift_at
#print axioms Execution.dot_at
#print axioms Execution.image_at
#print axioms Execution.correct_at
#print axioms stage_order
#print axioms store_order
#print axioms Test.placed
#print axioms Test.paired

end CVPRelease.OtherRows
