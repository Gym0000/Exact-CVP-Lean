import ExactCVP.ReleasePickRow
import ExactCVP.ReleaseMatVec
import ExactCVP.ReleaseShearRAM
import ExactCVP.ReleaseAfterDraw
import ExactCVP.ReleaseEndLeafRandomCase

/-!
# Returning the marked coefficients of one prepared leaf

`text` (524 instructions) runs the nonempty reader at the caller PC.
Register 218 protects the base of the row-major integer shear. Register
219 protects a distinct destination. The reader returns at offset 486,
the seven paid adapter operations finish at 493 and the unscaled product
returns at 524. A timeout still produces a valid vector.

* `release`, `placed` and `runs` use the original tagged tape. `Execution`
  retains the reader's exact access trace, handoff, reverse visits, both
  later calls and their real state transitions. `first_return` excludes
  accidental early exits and `exact_meters` gives every clock and peak.
* `from_input` obtains the widths from the input data. `Execution.lifted`
  gives the additive integer growth bound. `Execution.cache` preserves
  the projection cache, variance pairs, sheared rows and tape.
* `dispatch` (565 instructions) tests the child count in 211 first.
  `dispatch_placed` and `empty_placed` certify its branches. With an
  empty child only 211, 248 and 219 are inputs. `empty_stores` gives every
  high access and `EmptyExecution.read` identifies the zero result.
* `freshText` (539 instructions) prepends the physical uniform tape writer
  to the nonempty reader. `fresh_placed` and `FreshExecution.consumer`
  return the joint stopping law. `FreshExecution.then_segment` composes it
  with a later consumer without a clock reset.
* `Execution.polynomial` and `FreshExecution.polynomial` bound ticks, operand
  width, log-cost time and peak. `size_eq` displays the bit-length charge
  for the number of children. `Execution.sparse` also bounds all transient
  words and charges just 55 bank cells and two vectors for peak growth.
  Neither program builds the cumulative table.

All statements permit arbitrary prior contents in the working registers
and both writable high vectors. `packed_input` and `packed_fresh_input`
witness the layouts. Only the fresh writer overwrites the source tape.

Build the ReleaseEndLeaf files in the following suffix order, ending
with this file. Code, Layout, Budget, Image, Placed, Empty, Dispatch,
Prefix, FreshInput, FreshBudget, Fresh, Polynomial, Resources, Level,
Consumer, Packed, Boundary, Cases, Transfers, CopyWidth, Changed, Space,
High, RandomCase.
-/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Prepared Bases)

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
variable {d r D k H Y p dst : ℕ} {c : Prepared d r D k} {a : Bases}
    {m u : Memory} {W : Window}
variable {s : State} {P : Program}

/-- The complete caller interface. Every conjunct concerns the same
deterministic execution in the supplied host at the actual entry PC. -/
theorem release (b : Layout c a p dst) (hq : 0 < c.Q) (hn : 0 < c.nOrig)
    (hy : c.leaf.Small Y) (fields : PickRow.Chart c.leaf H)
    (h : Input c a p dst s.mem) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc)) :
    let n := 15*d+r
    let E := writes a dst n k
    let R := size c a p dst s.pc H Y
    let answer := (SeriesRows.prepare c.A c.hk c.t c.Q c.nOrig c.i c.J c.xs).read c.M c.tape
    ∃ y z u v rev, Execution P s y z u v c a p dst H Y rev ∧
      let count := fuel c rev
      run P count s = PMF.pure v ∧ v.pc = s.pc+524 ∧ v.halted = false ∧
      WordsAt v.mem dst (vw answer) ∧
      (∀ j : Fin n, v.mem (dst+j.val) = answer j ∧
        bits (v.mem (dst+j.val)) ≤ Y + LevelBits.liftGrowth n H c.J c.leaf.p) ∧
      v.mem 210 = (n : ℤ) ∧ v.mem 214 = (dst : ℤ) ∧
      E.card = 55 + 2*n ∧ PrefixIn text s.mem count E ∧ WritePrefix P s count E ∧
      SameOutside E s.mem v.mem ∧
      (∀ j ≤ count, ∀ w ∈ (run P j s).support,
        Resident c a p dst w.mem ∧ SameOutside E s.mem w.mem) ∧
      (∀ j < count, ∀ w ∈ (run P j s).support, s.pc ≤ w.pc ∧ w.pc < v.pc) ∧
      count ≤ tickFactor * R^5 ∧
      PrefixBounds P s count (window c a p dst H Y).hi (wordFactor * R^8) ∧
      v.time ≤ s.time + timeFactor * R^21 ∧
      v.peak ≤ max s.peak (space s.mem + spaceBudget n R) ∧
      (∀ j ≤ count, ∀ w ∈ (run P j s).support,
        (∀ i, w.mem i = s.mem i ∨ bits (w.mem i) ≤ 2*(wordFactor * R^8)+1) ∧
        space w.mem ≤ space s.mem + spaceBudget n R ∧
        w.peak ≤ max s.peak (space s.mem + spaceBudget n R)) ∧
      ∀ extra, run P (count+extra) s = run P extra v := by
  intro n E R answer
  obtain ⟨y,z,u,v,rev,e⟩ := placed b hq hn hy fields h live code
  obtain ⟨count,width,time,_⟩ := e.polynomial hq fields
  exact ⟨y,z,u,v,rev,e,e.paid.returned,e.paid.pc,e.paid.live,e.result.words,
    fun j => ⟨e.result.all j,e.lifted hn hy fields j⟩,e.result.args.rows,e.result.args.dest,
    b.card,e.paid.written,e.paid.stores,e.paid.frame,
    fun j hj w hw => ⟨(e.preserved j hj w hw).1,e.paid.during hj hw⟩,
    fun _ hj _ hw => first_return e.paid hj hw,count,width,time,e.peak b hq hy fields,
    e.sparse b hq hy fields,e.paid.resume⟩

-- Program values and executable resource formulas.
#print axioms PickRow.text
#print axioms MatVec.imageText
#print axioms TapeRAM.tapeText
#print axioms adapterOps
#print axioms adapter
#print axioms finish
#print axioms text
#print axioms zeroOps
#print axioms emptyText
#print axioms dispatch
#print axioms freshText
#print axioms marked
#print axioms window
#print axioms cap
#print axioms dispatchCap
#print axioms emptyTime
#print axioms freshCap
#print axioms timeFactor
#print axioms spaceBudget

-- Physical calls, use of the cache, cost and continuation.
#print axioms release
#print axioms runs
#print axioms placed
#print axioms first_return
#print axioms exact_meters
#print axioms Execution.polynomial
#print axioms Execution.cache
#print axioms Execution.sparse
#print axioms Execution.peak
#print axioms from_input
#print axioms then_runs
#print axioms dispatch_runs
#print axioms dispatch_placed
#print axioms empty_runs
#print axioms empty_placed
#print axioms EmptyExecution.read
#print axioms empty_stores
#print axioms fresh_placed
#print axioms fresh_from_input
#print axioms FreshExecution.polynomial
#print axioms FreshExecution.cache
#print axioms FreshExecution.sparse
#print axioms FreshExecution.consumer
#print axioms FreshExecution.then_segment

-- Placement and boundary proofs.
#print axioms packed_input
#print axioms packed_fresh_input
#print axioms Boundary.fallback
#print axioms Boundary.success
#print axioms Boundary.cross_block
#print axioms Boundary.full_cut
#print axioms Boundary.empty_dirty
#print axioms Boundary.zero_dimension
#print axioms Boundary.consumer_load
#print axioms Boundary.fresh

end CVPRelease.EndLeaf
