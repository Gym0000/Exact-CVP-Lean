import ExactCVP.ReleaseFreshHead
import ExactCVP.ReleaseCacheLeaf
import ExactCVP.ReleaseShearMatrixRAM
import ExactCVP.ReleaseShearRAM
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseAuxRowsConsumer
import ExactCVP.ReleaseAuxRowsTests

/-!
# Shared reverse rows for auxiliary ranks

Build the ReleaseAuxRows suffixes Code, Buffers, Blocks, Scan, Runs,
Price, Trace, Placed, Forest, Input, Shared, Consumer, Boundary, Tests,
then this entry file.

* `input_iff` specifies the five register reads and the packed integer
  prefix. `packed_input` realizes it over arbitrary prior memory.
* `text` is a fixed 221-instruction fragment. `placement` locates the
  matrix call at offset 9 and the batch call at offset 88. `Subruns`
  records live host executions and the materializer's access log.
* `runs`, `uniform`, `placed` and `release` accept any valid common scale.
  `suffix_placed` derives the representation from a projection.
* `shared_runs` and `shared_placed` require no sampling header.
  `Table.row` identifies every rational offset and coefficient.
  `Table.chart`, `forest`, `Result.shared` and `Execution.head` connect
  the published table to the direct head. The original-rank cached
  head and the variance tables are unchanged.
* `Execution.polynomial_bound` accepts any explicit bound on just the
  packed words. `release` uses their actual maximum bit length.
  `next_eq` and `writes_card` separate the count of additional cells
  from the bit cost of storing addresses.
-/

namespace CVPRelease.AuxRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber (Maps)
open EndLeaf (Request)
open GramRebase (Represents cache)
open ShearRAM (rowLen batchText batchTicks batchWrites)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {d r m c j src F : ℕ} {D : ℤ} {X : GramCore.Data m (15*d+r)}
  {y : GramCore.Column m} {q : Request d r m c} {C : LevelReuse.Cache (15*d+r)}
  {u v : Memory} {P : Program} {s z : State}

/-- Single-invocation contract. The same actual execution pays for both
calls and publishes the reader-ready data. The five descriptors and
the packed prefix are the only required memory contents.
Cleanliness, when supplied, is propagated beyond the last denominator. -/
theorem release (hd : d = 0) (level : q.J = j+1)
    (rep : Represents X y D q.A q.t) (full : LinearIndependent ℚ q.A.col)
    (h : Input (cache D X y) q.hk j src F s.mem)
    (live : s.halted = false) (site : At P s.pc (image s.pc)) :
    let n := 15*d+r
    let C := cache D X y
    let W := machineWindow C q F
    let E := writes d r c q.J F
    let B := CacheLeaf.rowBits C q.hk
    let T := polynomial n c q.J B F.size s.pc.size
    let S := spaceBudget n c q.J B F.size
    ∃ z k, Execution C q src F P s z k ∧
      Runs W text s.mem (budget C q) E (Result C q src F s.mem) ∧
      Steps W text s.mem z.mem k ∧ run P k s = PMF.pure z ∧
      z.pc = s.pc+221 ∧ z.halted = false ∧
      PrefixIn text s.mem k E ∧ WritePrefix P s k E ∧ SameOutside E s.mem z.mem ∧
      Subruns C q src F P s z k ∧
      (∃ states ops, GaussRAM.PriceTrace P s z k states ops ∧
        z.time = s.time + ∑ i ∈ Finset.range k, instructionCost (states i).mem (ops i)) ∧
      k ≤ budget C q ∧ k ≤ fuel n c q.J (B+q.J+2) ∧
      z.time ≤ s.time + price C q F s.pc ∧ z.time ≤ s.time + T ∧
      z.peak ≤ max s.peak (space s.mem + S) ∧ FlagImage.Local P s z T ∧
      (∀ i ≤ k, ∀ x ∈ (run P i s).support, During C q src F s x T S) ∧
      z.mem 155 = (dst n F : ℤ) ∧ z.mem 113 = ((F + increment n c : ℕ) : ℤ) ∧
      WordsAt z.mem (dst n F) q.base.leaf.problem.rows ∧
      Table q.A q.t q.hk F z.mem ∧ ForHeaders q F z.mem ∧
      Packed C q.hk src F z.mem ∧ z.mem 257 = s.mem 257 ∧
      (∀ i, 140 ≤ i → i < 200 → i ≠ 155 → z.mem i = s.mem i) ∧
      (∀ i, 257 ≤ i → i < F → z.mem i = s.mem i) ∧
      (∀ i ≥ next n c F, z.mem i = s.mem i) ∧
      (Guest.Clean F s.mem → Guest.Clean (next n c F) z.mem) ∧
      ∀ more, run P (k+more) s = run P more z := by
  intro n C W E B T S
  obtain ⟨z,k,e⟩ := placed hd level rep full h live site
  have r := e.result
  have b : Bounded C q.hk B := bounded_iff.mpr le_rfl
  obtain ⟨count,localRun,peak,prefixes⟩ := e.polynomial_bound b
  exact ⟨z,k,e,e.paid.runs e.paid.count r,e.paid.steps,e.paid.returned,e.paid.pc,
    e.paid.live,e.paid.written,e.paid.stores,e.paid.frame,e.parts,e.paid.trace,
    e.paid.count,count,e.paid.cost,localRun.time,peak,localRun,prefixes,r.base,
    r.free.trans (congrArg Nat.cast (next_eq ..)),r.rows,r.table hd,r.headers hd,r.packed,
    r.frame.old 257 le_rfl h.front,
    fun i lo hi ne => r.frame.regs i (by omega) (by omega) (by omega) ne,
    r.frame.old,r.frame.tail,r.clean,e.paid.resume⟩

-- Executable fragments, encodings and resource polynomials.
#print axioms setupOps
#print axioms ShearMatrixRAM.text
#print axioms linkOps
#print axioms ShearRAM.batchText
#print axioms publishOps
#print axioms text
#print axioms image
#print axioms request
#print axioms ptr
#print axioms integers
#print axioms rationalRows
#print axioms increment
#print axioms ticks
#print axioms polynomial
#print axioms spaceBudget

-- Mathematical and physical contracts.
#print axioms placement
#print axioms next_eq
#print axioms input_iff
#print axioms CacheLeaf.fits
#print axioms CacheLeaf.arrays
#print axioms scale_independent
#print axioms runs
#print axioms shared_runs
#print axioms shared_placed
#print axioms suffix_placed
#print axioms Execution.physical
#print axioms Execution.polynomial_bound
#print axioms Execution.zero_coins
#print axioms Table.row
#print axioms Table.chart
#print axioms Output.headers
#print axioms forest
#print axioms packed_forest
#print axioms Result.shared
#print axioms Execution.head
#print axioms Boundary.zero_cut
#print axioms Boundary.empty
#print axioms Boundary.positive_rank_empty_cut
#print axioms Boundary.signed_words
#print axioms Boundary.signed_run
#print axioms release

end CVPRelease.AuxRows
