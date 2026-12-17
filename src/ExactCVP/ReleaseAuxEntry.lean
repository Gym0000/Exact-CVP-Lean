import ExactCVP.ReleaseLayerCache
import ExactCVP.ReleaseLayerOriginal
import ExactCVP.ReleaseSpineRise
import ExactCVP.ReleaseSpineLaw
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseAuxEntryScale
import ExactCVP.ReleaseAuxEntryTests

/-!
# Auxiliary emission through the shared chart and weights

The closed 1082-instruction image links the original 316 instructions of
LayerCache, eight paid argument writes and the 758 instructions of
LayerTables. It returns immediately after ChartPack. No loop over spine
records, forest initializer, sampler, selector or spill code is appended.

* `release` exposes the complete positioned path and its three breakpoints.
  `execute` gives the same contract as a compact Execution. `placed`
  chooses the endpoint before the host is supplied. `from_rise` starts
  from a noninitial publication, allowing intervening spills.
* `Input` specifies the two source arrays, registers 160–164 and 167–168,
  the descriptor in 170–179, a live PC and the clean frontier. `Valid`
  relates both frames to the original basis and checks memory bounds.
  The original packed input may use any positive common scale.
* `Handoff.bank` gives 140–147, 150–158 and 180–186. Register 146 still
  points just past the cache. The final free pointer is 113. The integer
  chart starts at 155's address, followed by target products, the temporary
  diagonal and the rational pairs at 157's address. The tape stride is 158.
* `Handoff.unsheared` gives the chart at the original suffix type.
  `Chart.line` decodes its coordinates at the cast forest type.
  `Execution.reader` covers nonempty children, `Handoff.empty` the empty arm.
  `Job.mark_reader` and `Handoff.recorded` identify the typed continuation.
  The caller is responsible for saving 205, 217 and 218.

Build in order with stem ReleaseAuxEntry and suffixes Code, Path, Tables,
Data, Feed, Frame, Run, Weights, Chart, Meaning, Reader, Handoff, Spine,
Scale, Fixture, Boundary, Tests, then this entry.
-/

namespace CVPRelease.AuxEntry

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (Represents cache scale)
open Spec (Basis Coeff)
open PickScan (Fraction)
open ForestArgs (Args emitArgs)
open FlagImage (Local)
open Spine (Frame)
open RationalChart (projectOff)
open CVPBase (gsLengthSq)

open LinftySVP.Algorithm (space instructionCost)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

variable {m n : ℕ} {j : Job m n} {s : State} {P : Program}

/-- One execution at the real entry PC with the actual input clock and
peak. The cache, header and tables return at 316, 324 and 1082. The
witness k is dynamic table fuel. All assertions use a single final state
and the same sequence of paid instructions.

The score view is at the current rank before the local cut. The child
table is cast to the residual rank. Both the chart and its rational
stride are returned even when that table contains no rows. -/
theorem release (ok : Valid j) (input : Input j s) (site : At P s.pc (program s.pc)) :
    let B := price ok s.pc
    let E := writes ok
    let C := LayerCache.ticks m n j.cur.start
    let F := (plan ok).next
    ∃ b a z k W,
      let T := C + (8 + k)
      Execution ok P s z k ∧ Split ok P s b a z k ∧
      run P C s = PMF.pure b ∧ b.pc = s.pc+316 ∧
      run P 8 b = PMF.pure a ∧ a.pc = s.pc+324 ∧
      Feed j a ∧ At P a.pc (LayerTables.program a.pc) ∧
      run P k a = PMF.pure z ∧ Finished ok a z ∧
      Local P s z B ∧ run P T s = PMF.pure z ∧ z.pc = s.pc+1082 ∧ z.halted = false ∧
      Runs W text s.mem T E (fun v => v = z.mem ∧ Handoff ok v) ∧
      Steps W text s.mem z.mem T ∧ PrefixIn text s.mem T E ∧
      SameOutside E s.mem z.mem ∧ WritePrefix P s T E ∧
      PrefixBounds P s T W.hi (W.env (s.pc+1082)).width ∧
      (∀ r ≤ T, ∀ u ∈ (run P r s).support, u.halted = false ∧
        SameOutside E s.mem u.mem ∧ Preserved ok s.mem u.mem) ∧
      (∀ r < T, ∀ u ∈ (run P r s).support, s.pc ≤ u.pc ∧ u.pc < z.pc) ∧
      (∀ i, 160 ≤ i → i < 180 → z.mem i = s.mem i) ∧
      (∀ i, 257 ≤ i → i < j.free → z.mem i = s.mem i) ∧
      Handoff ok z.mem ∧ z.mem 113 = (F:ℤ) ∧ Guest.Clean F z.mem ∧
      ForestArgs.Input (emitArgs n j.cur.cols j.cur.result.index j.afterCache) z.mem ∧
      LayerCache.Ports j.free m n j.cur.start j.den z.mem ∧
      Edge.TableAt z.mem (z.mem 182).toNat (GramRebase.projected j.X j.y j.cur.start) ∧
      Edge.RowAt z.mem (z.mem 183).toNat j.rhs ∧
      Represents j.cols j.rhs (z.mem 181) j.basis j.point ∧
      CacheRAM.Materialized (z.mem 184).toNat j.current z.mem ∧
      WordsAt z.mem (z.mem 155).toNat j.chartWords ∧
      WordsAt z.mem (z.mem 157).toNat j.widthWords ∧
      z.mem 158 = (j.stride:ℤ) ∧ 0 < j.stride ∧
      WordsAt z.mem (z.mem 152).toNat (j.xs.flatMap vw) ∧
      WordsAt z.mem ((z.mem 151).toNat-(z.mem 150).toNat) j.weightWords ∧
      WordsAt z.mem (z.mem 151).toNat j.sums ∧ markBits z.mem = j.marks.bits ∧
      T ≤ B ∧ z.time ≤ s.time+B ∧ z.peak ≤ max s.peak (space s.mem+2*B) ∧
      (∃ path op, GaussRAM.PriceTrace P s z T path op ∧
        z.time = s.time + ∑ i ∈ Finset.range T, instructionCost (path i).mem (op i)) ∧
      ∀ extra, run P (T+extra) s = run P extra z := by
  intro B E C F
  obtain ⟨z,k,e⟩ := execute ok input site
  obtain ⟨b,a,split⟩ := e.split
  obtain ⟨_,post⟩ := split.arrays.paid
  obtain ⟨w,pay⟩ := e.paid
  have out := e.handoff
  have keep := e.keep
  have score := out.meaning.scores
  have chart := out.chart
  have weights := out.weights
  refine ⟨b,a,z,k,w,?_⟩
  intro T
  exact ⟨e,split,split.cache.paid.returned,split.pcs.1,split.header.returned,split.pcs.2.1,
    split.ready.feed,split.arrays.site,post.returned,split.arrays.finished,e.localRun,
    pay.returned,e.pc,pay.live,pay.toReturn.runs le_rfl ⟨rfl,out⟩,pay.steps,pay.written,
    pay.frame,pay.stores,pay.bounds,fun _ hr _ hu => e.during hr hu,
    fun _ hr _ hu => EndLeaf.first_return pay hr hu,keep.main,keep.prior,out,chart.next,keep.clean,
    out.args,out.resident.ports,score.matrix,score.target,score.castRep,
    by rw [out.resident.ports.dest,Int.toNat_natCast];exact out.resident.cells,
    chart.packed,chart.widths,chart.stride,chart.positive,weights.children,weights.individual,
    weights.cumulative,out.mark_length,pay.count,pay.cost,pay.peak,pay.trace,e.resume⟩

#print axioms LayerCache.program
#print axioms installOps
#print axioms installText
#print axioms prepareText
#print axioms weightText
#print axioms chartText
#print axioms tablesText
#print axioms LayerTables.program
#print axioms text
#print axioms program
#print axioms markBits
#print axioms seq_code
#print axioms prepare_image
#print axioms weight_image
#print axioms chart_image
#print axioms tables_image
#print axioms image
#print axioms size
#print axioms length
#print axioms deterministic
#print axioms install_exact
#print axioms Path.identify
#print axioms Path.live
#print axioms Path.pc
#print axioms Path.frame
#print axioms Paid.seq
#print axioms Paid.placed
#print axioms transfer_path
#print axioms tables
#print axioms Job.rank_eq
#print axioms Job.residual
#print axioms Job.cut_le
#print axioms Job.rows_length
#print axioms Job.row_words
#print axioms Job.dimensions
#print axioms Job.extent
#print axioms Job.cache_end
#print axioms Job.score_end
#print axioms Record.keep
#print axioms Sources.keep
#print axioms Input.cache
#print axioms Valid.positive
#print axioms Valid.args
#print axioms Valid.layout_at
#print axioms setup
#print axioms Ready.build
#print axioms Valid.projected
#print axioms Valid.context
#print axioms order
#print axioms table_excludes
#print axioms Split.pcs
#print axioms Split.returned
#print axioms Split.paid
#print axioms Split.data
#print axioms execute
#print axioms placed
#print axioms from_rise
#print axioms Execution.runs
#print axioms Execution.during
#print axioms Execution.pc
#print axioms Execution.returned
#print axioms Execution.resume
#print axioms Execution.keep
#print axioms Execution.data
#print axioms Execution.finished
#print axioms Execution.reader
#print axioms Execution.handoff
#print axioms Execution.meaning
#print axioms Handoff.unsheared
#print axioms Handoff.empty
#print axioms Handoff.mark_length
#print axioms Job.mark_reader
#print axioms Handoff.recorded
#print axioms Handoff.compatible
#print axioms Job.lookup
#print axioms Job.cumulative
#print axioms Job.lengths
#print axioms Job.identity
#print axioms Job.widthWords_flat
#print axioms weight_ports
#print axioms weight_limits
#print axioms weights
#print axioms WeightsAt.cells
#print axioms plan_value
#print axioms Chart.layout
#print axioms Chart.width
#print axioms Chart.line
#print axioms Chart.request
#print axioms Record.pair
#print axioms Record.margin_value
#print axioms Record.terminal
#print axioms Valid.level
#print axioms meaning
#print axioms Valid.withSource
#print axioms change_scale
#print axioms release
#print axioms Boundary.host_at
#print axioms Boundary.mixed_addresses
#print axioms Boundary.end_addresses
#print axioms Boundary.empty_child
#print axioms Boundary.one_empty_row
#print axioms Boundary.zero_offset

end CVPRelease.AuxEntry
