import ExactCVP.ReleaseScaledWeights
import ExactCVP.ReleaseLeafBatch
import ExactCVP.ReleaseVarianceRAM
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleaseLeafPortsCached
import ExactCVP.ReleaseLeafPortsBoundary
import ExactCVP.ReleaseLeafPortsRates
import ExactCVP.ReleaseLeafPortsExample

/-!
# Preparing the nonempty batch producer from resident shared arrays

The deterministic 35-instruction `text` uses the child count in 221, the
two builder pointers in 223 and 224, and six words at 225 through 230
(rank, original rank, first free address, reverse rows, shear, batch count).
Registers 251, 252 and 254 hold the cut, pair pointer and scalar stride.
The text reads the last inclusive sum once. Setup's physical halving loop
measures its predecessor. Two products compute the cube of the original
rank. The text charges all ticket blocks and all reverse blocks, regardless
of early acceptance. No tape word or tape length is supplied.

* `release` gives the deterministic call at an arbitrary location. The same
  exit carries both the paid execution and all the producer arguments.
  `Execution.physical` includes the exact price trace and continuation.
  `Execution.ports` spells out the intermediate lengths and register values.
* `input_iff` and `from_words` expose the raw entry. `of_builder`,
  `of_handoff` and `Waiting.input` reuse the upstream outputs. `packed_input`
  realizes a contiguous entry over arbitrary previous memory.
* `producer` includes the randomized batch and returns live at offset 600.
  `Result.accounting` follows each stopped path and protects all source
  arrays, including at the internal boundary. `input_cost` charges the
  prelude once using only input dimensions and bit lengths. `area_iff` gives the high write footprint.
* `cache_runs` and `cache_producer` optionally prepend a precision calculation
  and VarianceRAM, without assuming the stride or the variance pairs.
* `Boundary.total_one` tests the raw unit-mass case. `Boundary.series_mass`
  explains why no positive release series has that mass.
  `Boundary.dirty_zero` and `Boundary.signed_pair` cover actual requests.

Compile the ReleaseLeafPorts suffixes in order Code, Blocks, Path, Cost,
Layout, Input, Placed, Batch, Trace, Packed, Handoff, Cache, Cached, Unit,
Boundary, Rates, Example, then this entry.
-/

namespace CVPRelease.LeafPorts

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open EndLeaf (Request)

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open CVP.BinaryFiber CVPBase RationalChart

variable {d r D c k pc : ℕ} {q : Request d r D c} {a : Bases} {m u : Memory}
    {s z : State} {P : Program}

/-- Standalone public contract. The subsequent producer requires a positive
original rank and independent basis columns. This preparation only needs
positivity of the request variance. -/
theorem release (hq : 0 < q.Q) (b : Layout q a) (h : Input q a k s.mem)
    (live : s.halted = false) (code : At P s.pc (image s.pc)) :
    let T := mass q
    let j := ticks T
    let W := (params q a k).W T
    let B := budget q a k s.pc
    let J := job q a k s.pc
    J.Layout ∧ J.pc = s.pc+35 ∧
    q.reader.count = (q.nOrig^3+2) * Nat.clog 2 T + c * stride q ∧
    j ≤ 29+7*(2*q.xs.length.size + q.nOrig^3 + 3) ∧
    W.unit (s.pc+35) * j ≤ fee B ∧
    Runs W text s.mem j writes (fun u =>
      Input q a k u ∧ (params q a k).Output T u ∧ ∀ pc, (job q a k pc).Input u) ∧
    ∃ z, Execution q a k P s z ∧ Steps W text s.mem z.mem j ∧
      run P j s = PMF.pure z ∧ z.pc = J.pc ∧ z.halted = false ∧
      PrefixIn text s.mem j writes ∧ SameOutside writes s.mem z.mem ∧
      WritePrefix P s j writes ∧ PrefixBounds P s j a.free B ∧
      Ticket.Executed P writes s j [(a.sums+(q.xs.length-1),(T : ℤ))] ∧
      (∀ i ≤ j, ∀ v ∈ (run P i s).support, SameOutside writes s.mem v.mem ∧
        Input q a k v.mem ∧ ∀ l, 256 < l → v.mem l = s.mem l) ∧
      (∀ i < j, ∀ v ∈ (run P i s).support, s.pc ≤ v.pc ∧ v.pc < z.pc) ∧
      TapeRAM.PrefixSafe P s j (fee B) writes ∧
      (∃ states ops, GaussRAM.PriceTrace P s z j states ops ∧
        z.time = s.time + ∑ i ∈ Finset.range j, instructionCost (states i).mem (ops i)) ∧
      z.time ≤ s.time + fee B ∧ z.peak ≤ max s.peak (space s.mem + 2*fee B) ∧
      TapeRAM.Args z.mem a.free q.reader.count ∧ PickRow.Arrays q.base.leaf (bases q a) z.mem ∧
      z.mem 100 = (k : ℤ) ∧ z.mem 218 = (a.mat : ℤ) ∧ z.mem 219 = (dest q a : ℤ) ∧
      J.Input z.mem ∧ ∀ more, run P (j+more) s = run P more z := by
  intro T j W B J
  obtain ⟨z,e⟩ := placed hq b h live code
  obtain ⟨steps,_,price⟩ := polynomial hq a k s.pc
  obtain ⟨ret,pc,on,pre,fr,wr,bounds,meters,obs,control,trace,cost,peak,resume⟩ := e.physical
  exact ⟨b.batch k s.pc,rfl,count_eq q,steps,price,runs hq b h,z,e,e.call.paid.steps,
    ret,pc,on,pre,fr,wr,bounds,obs,fun _ hi _ hv => e.during hi hv,control,meters,trace,cost,
    peak,e.ready.leaf.draw,e.ready.leaf.arrays,e.ready.count,e.ready.leaf.matPtr,
    e.ready.leaf.destPtr,e.ready,resume⟩

/-- Raw arrays and compact descriptors suffice even when the caller
has retained none of the other intermediate values of the builders. -/
theorem from_words (hq : 0 < q.Q) (b : Layout q a)
    (children : s.mem 221 = (q.xs.length : ℤ))
    (desc : WordsAt s.mem 223 (descriptor q a k))
    (cut : WordsAt s.mem 251 [c,a.qs]) (scalar : s.mem 254 = (stride q : ℤ))
    (sums : WordsAt s.mem a.sums (cumulative q))
    (records : WordsAt s.mem a.table (q.xs.flatMap vw))
    (rows : WordsAt s.mem a.rows q.base.leaf.problem.rows)
    (pairs : WordsAt s.mem a.qs q.base.leaf.problem.widths)
    (matrix : WordsAt s.mem a.mat (zm (Shear.T q.M q.J)))
    (live : s.halted = false) (code : At P s.pc (image s.pc)) :
    ∃ z, Execution q a k P s z ∧ (job q a k s.pc).Layout ∧ (job q a k s.pc).Input z.mem := by
  have input : Input q a k s.mem :=
    input_iff.mpr ⟨children,desc,cut,scalar,sums,records,rows,pairs,matrix⟩
  obtain ⟨z,e⟩ := placed hq b input live code
  exact ⟨z,e,b.batch k s.pc,e.ready⟩

-- Executable fragments and images.
#print axioms headOps
#print axioms PickTicket.fetchTotal
#print axioms Setup.halveOps
#print axioms Setup.sizeText
#print axioms measure
#print axioms finishOps
#print axioms text
#print axioms image
#print axioms LeafBatch.text
#print axioms combined
#print axioms combinedImage
#print axioms precisionOps
#print axioms VarianceRAM.text
#print axioms cacheText
#print axioms fromCache
#print axioms cacheImage

-- Principal specifications and their dependencies.
#print axioms clean
#print axioms text_size
#print axioms combined_size
#print axioms fromCache_size
#print axioms Params.path
#print axioms Params.runs
#print axioms Params.polynomial
#print axioms count_eq
#print axioms reservation
#print axioms input_iff
#print axioms Input.dirty
#print axioms packed_input
#print axioms of_handoff
#print axioms of_builder
#print axioms Waiting.input
#print axioms ready
#print axioms runs
#print axioms polynomial
#print axioms placed
#print axioms Execution.ports
#print axioms Execution.physical
#print axioms release
#print axioms from_words
#print axioms producer
#print axioms area_iff
#print axioms batch_polynomial
#print axioms packed_bits
#print axioms input_cost
#print axioms stride_bits
#print axioms Result.accounting
#print axioms cache_runs
#print axioms cache_price
#print axioms cache_producer
#print axioms Boundary.series_mass
#print axioms Boundary.total_one
#print axioms Boundary.power_edge
#print axioms Boundary.zero_cut
#print axioms Boundary.zero_count
#print axioms Boundary.dirty_zero
#print axioms Boundary.three_ports
#print axioms Boundary.signed_pair

end CVPRelease.LeafPorts
