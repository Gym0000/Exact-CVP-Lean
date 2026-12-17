import ExactCVP.ReleaseLeafPorts
import ExactCVP.ReleaseVarianceRAM
import ExactCVP.ReleaseShearRAM
import ExactCVP.ReleaseGramRebase
import ExactCVP.ReleaseAdjCheck
import ExactCVP.ReleaseCacheLeafSuffix
import ExactCVP.ReleaseCacheLeafExample
import ExactCVP.ReleaseCacheLeafResident

/-!
# The leaf producer on a common-scale Gram cache

Build ReleaseCacheLeaf suffixes Math, Runs, Input, Prepare, Placed, Producer,
Trace, Suffix, Packed, Tapes, Boundary, Example, Resident, then this file.

* `raw`, `read`, `widths_eq`, `peak_prefix` and `arrays` identify the
  normalized results for every cut. `suffix` supplies a new representation
  and full rank after projection. `suffix_producer` uses it directly.
* `input_iff` specifies the entry words. `of_materialized` takes the
  matrix, targets and two diagonals in place. `packed_input` constructs
  the simultaneous entry over arbitrary old memory.
* `runs` and `placed` handle the deterministic 243 instructions alone.
  `Execution.split` and `Scan.split` locate both writers on that run.
  `fee_eq` expands the log-cost charge using the supplied integer fields.
* `cache_producer` enters the original 712 instructions with rows resident.
  `producer` starts 131 instructions earlier, computing the rows as well.
  Both use `LeafPorts.producer`. `release` also retains the actual random
  tapes via the batch loop's tape history, with the same output law.
* `Accounting` follows the stopped path through the handoff. `area_iff`
  gives the high footprint. `Accounting.resident` lets a caller retain
  the full cache if it stays outside that footprint.
-/

namespace CVPRelease.CacheLeaf

open LinftySVP.Algorithm (Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramRebase (Represents cache)
open EndLeaf (Request Sample)
open LeafPorts (Bases job stride fuel time dest)
open LeafBatch (Row joint tapeProduct project)
open CVPRelease.Flow (Exit Segment)

variable {d r m c k : ℕ} {D : ℤ} {X : GramCore.Data m (15*d+r)} {y : GramCore.Column m}
    {q : Request d r m c} {a : Bases} {s : ShearRAM.Pointers} {v : VarianceRAM.Bases}
    {P : Program} {z : State}

/-- Full physical contract in a live caller. The two tables, scalar
reservation, and tape length come from the code. All batch observations
come from the same stopping measure, including the exhaustion pattern. -/
theorem release (rep : Represents X y D q.A q.t) (full : LinearIndependent ℚ q.A.col)
    (hq : 0 < q.Q) (hn : 0 < q.nOrig)
    (b : Layout q a s v) (h : Input (cache D X y) q a k s v z.mem)
    (live : z.halted = false) (code : At P z.pc (image z.pc)) :
    let C := cache D X y
    let B := ticks C q
    let T := fee C q s v z.pc
    let E := writes q a s
    let W := window C q s v
    ∃ w j u, ∃ τ : PMF (Exit (List (Sample q))),
      let μ := τ.map (project q)
      Execution C q a k s v P z w j ∧
      Runs W prelude z.mem B E (Ready C q a k v) ∧
      run P j z = PMF.pure w ∧ w.pc = z.pc+243 ∧ w.halted = false ∧
      PrefixIn prelude z.mem j E ∧ SameOutside E z.mem w.mem ∧
      j ≤ B ∧ w.time ≤ z.time + T ∧
      WordsAt w.mem a.rows q.base.leaf.problem.rows ∧
      WordsAt w.mem a.qs q.base.leaf.problem.widths ∧
      w.mem 212 = (q.base.leaf.w : ℤ) ∧ w.mem 254 = (stride q : ℤ) ∧
      w.mem 213 = ((c * stride q : ℕ) : ℤ) ∧
      LeafPorts.Input q a k w.mem ∧ LeafPorts.Execution q a k P w u ∧
      u.pc = z.pc+278 ∧ u.mem 201 = (q.reader.count : ℤ) ∧ (job q a k w.pc).Input u.mem ∧
      Tapes q a k P z w u j B T E τ ∧
      τ.map (fun x => (failures q x.value, LeafBatch.read (15*d+r) x.state.mem)) =
        (tapeProduct q k).map (fun ts => (failures q ts, ts.map (q.reader.read q.M))) ∧
      Segment P z (j + fuel q a k w.pc) μ ∧ μ.map Exit.value = joint q k ∧
      μ.map (fun x => LeafBatch.read (15*d+r) x.state.mem) = joint q k ∧
      ∀ x ∈ μ.support, x.state.pc = z.pc+843 ∧ x.state.halted = false ∧
        x.state ∈ (run P x.ticks z).support ∧ x.value.length = k ∧
        WordsAt x.state.mem (dest q a) (x.value.flatMap vw) ∧
        x.ticks ≤ B + fuel q a k w.pc ∧
        x.state.time ≤ z.time + (T + time q a k w.pc) ∧
        Accounting q a k P z w j T E x := by
  intro C B T E W
  obtain ⟨w, j, u, τ, e, tapes⟩ := tape_producer rep full hq hn b h live code
  have prod := tapes.output
  have entry := e.ready.ports
  have pc : w.pc = z.pc+243 := e.paid.pc
  refine ⟨w, j, u, τ, e, e.paid.runs e.paid.count e.ready,
    e.paid.returned, pc, e.paid.live, e.paid.written, e.paid.frame, e.paid.count, e.paid.cost,
    entry.arrays.rows, entry.arrays.pairs, e.ready.scan.peak, e.ready.scan.stride,
    e.ready.scan.total, entry, prod.ports, by rw [prod.ports.call.exit_pc, pc],
    prod.entry.leaf.draw.len, prod.entry, tapes, tapes.failure_law, prod.segment, prod.labels,
    prod.memory, ?_⟩
  intro x hx
  have res := prod.exits x hx
  exact ⟨res.pc.trans (by rw [pc]), res.live, prod.segment.physical x hx, res.length, res.data,
    res.count, res.clock, res.accounting e.paid b.ports entry⟩

-- Fixed programs and concrete encodings.
#print axioms GramRebase.cache
#print axioms ShearRAM.batchText
#print axioms VarianceRAM.text
#print axioms LeafPorts.precisionOps
#print axioms LeafPorts.cacheText
#print axioms LeafPorts.fromCache
#print axioms LeafPorts.cacheImage
#print axioms LeafPorts.combined
#print axioms LeafBatch.text
#print axioms prelude
#print axioms text
#print axioms image
#print axioms rowBits
#print axioms shearBits
#print axioms fields
#print axioms ticks
#print axioms window
#print axioms cacheWindow
#print axioms cacheTicks
#print axioms failures
#print axioms suffixBasis
#print axioms inclusive
#print axioms payload
#print axioms Boundary.C

-- Logical prices and write sets.
#print axioms fee
#print axioms writes
#print axioms registers

-- Mathematics, composition and tests.
#print axioms raw
#print axioms read
#print axioms scalar
#print axioms words_eq
#print axioms widths_eq
#print axioms fields_positive
#print axioms fields_q
#print axioms peak_prefix
#print axioms peak
#print axioms normalized
#print axioms arrays
#print axioms suffix
#print axioms writers
#print axioms of_materialized
#print axioms packed_input
#print axioms handoff
#print axioms cache_runs
#print axioms runs
#print axioms placed
#print axioms Execution.physical
#print axioms cache_producer
#print axioms producer
#print axioms Result.accounting
#print axioms suffix_producer
#print axioms Tapes.failure_law
#print axioms tape_producer
#print axioms Boundary.zero_cut
#print axioms Boundary.empty
#print axioms Boundary.factor
#print axioms Boundary.empty_shear
#print axioms Boundary.signed_pair
#print axioms release

end CVPRelease.CacheLeaf
