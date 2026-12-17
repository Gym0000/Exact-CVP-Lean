import ExactCVP.ReleaseFreshHead
import ExactCVP.ReleaseTreeHead
import ExactCVP.ReleaseForestCost
import ExactCVP.ReleaseLevelBits
import ExactCVP.ReleaseRecursiveWidth
import ExactCVP.ReleaseCacheLeaf
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseHeadRateBoundary

/-!
# Polynomial cost of a fresh tree head

Build ReleaseHeadRate with suffixes Input, Size, Cost, Allocation, Job,
Polynomial, Uniform, Placed, Forest, Trees, Family, Packed, Boundary,
then this entry.

* `release` gives explicit polynomial majorants for both link choices
  and all maps at the very same input. `field_le` keeps the individual
  LevelBits arguments. `cache_eq` and `cache_le_wire` handle precisely
  the integer chart prefix. `of_signed` accepts per-word bounds.
* `allocation` is exact, including zero-length arrays. The non-output
  increment is bounded using the reader alone. Neither this increment
  nor the scalar price needs the numerical mark count.
* `physical` specializes to a placed image. Use `Placed.all` to obtain
  any particular matrix and `Placed.ports` for the final Runs judgment.
  `packed_run` realizes the inputs over arbitrary old memory.
* `every_tree` and `execute` use a common bound across the visits
  to one site. `auxiliary_slot` identifies the measured auxiliary
  charges, `slot_total` adds the row storage, and `chain` reuses a
  recursive projection and child certificate.
* `polynomial` proves degree at most 36. `uniform_rate` and `meter_rate`
  give rate-zero substitutions. `Rates.actual` applies directly to
  families of actual fees and widths. `Rates.linear` separates the
  cost of processing k marks from the scalar cost.

The physical contract ends at the entry of the existing LeafBatch.
-/

namespace CVPRelease.HeadRate

open EndLeaf (Request)
open TreeHead (Args keyed)
open ForestLoop (Batch)
open FreshForest (job prepareTime pre)
open LinftySVP.Algorithm (State Program)

/-- The numerical estimate only needs the old base inequalities.
The tape, chart, selected widths, and result pointers are conclusions.
Even the uniform cost of a keyed template is independent of that key. -/
theorem release (t : Batch) (a : Args) {D c : ℕ} (q : Request t.d t.r D c) (pc : ℕ)
    (full : LinearIndependent ℚ q.A.col) (pos : 0 < q.Q) (old : Before a) :
    let b := inputSize a q pc
    let U := scalar b
    U ≤ scalar 1 * (b+1)^36 ∧
    TreeHead.Cached.cacheBits q ≤ cacheBound b ∧
    (LeafPorts.stride q).size ≤ strideBound b ∧
    q.reader.count ≤ tapeBound b ∧
    ∀ mode, Uniform t a q pc mode U ∧
      overhead mode t q ≤ allocationBound (readerSize q) ∧
      ∀ M, let J := job mode t a q pc M
        prepareTime (t := t) mode a (keyed q M) pc ≤ prepareBound b ∧
        J.q = keyed q M ∧ J.k = a.k ∧
        J.H ≤ fieldBound b ∧ J.Y ≤ b ∧ J.W.width ≤ wordBound b ∧
        J.R ≤ radiusBound b ∧ (∀ i ≤ a.k, leafRadius J i ≤ radiusBound b) ∧
        J.dst = a.p + overhead mode t q ∧
        J.stop = J.dst + a.k*t.n ∧
        J.stop ≤ a.p + allocationBound (readerSize q) + a.k*t.n ∧
        J.dst.size ≤ portBound b ∧ J.stop.size ≤ addressBound b := by
  intro b U
  obtain ⟨s,x⟩ := sizes (le_refl (inputSize a q pc))
  refine ⟨scalar_le b,s.cache full,s.stride full pos,s.tape full pos,?_⟩
  intro mode
  have extra := overhead_le (t := t) (reader_of_le (le_refl (readerSize q))) full pos mode
  refine ⟨from_input full pos old pc mode,extra,?_⟩
  intro M J
  have h := selected (t := t) s x full pos old mode M
  have dst := (allocation (t := t) mode a q pc M).2.2.2.1
  have time := (invariant (t := t) mode a q pc M q.M).1
  exact ⟨time.trans_le (prepare_le (t := t) s x full pos mode),rfl,rfl,h.field,h.child,
    h.width,h.radius,h.each,dst,h.stop,h.stop.trans_le (Nat.add_le_add_right
      (dst.trans_le (Nat.add_le_add_left extra _)) _),h.dstBits,h.stopBits⟩

/-- The direct image uses one set of resident rational rows at c = 0,
d = 0 or r = 0. The general image reads a resident integer projection
cache and runs the row writer after the draw. Both use the same bound,
independent of the host suffix and all old workspace contents. -/
theorem physical {t : Batch} {a : Args} {D c : ℕ} {q : Request t.d t.r D c}
    {mode : Bool} {P : Program} {s : State}
    (e : TreeHead.Entry a q s.mem) (src : Source mode t a q s.mem)
    (live : s.halted = false) (site : Guest.Placed P s.pc (pre mode s.pc)) :
    (pre mode s.pc).length = (if mode then 308 else 165) ∧
    ∃ fuel price E μ, Placed mode t a q P s (scalar (inputSize a q s.pc)) fuel price E μ := by
  refine ⟨?_,placed e src live site (from_input e.valid.full e.valid.positive
    (before_of_fit e.fit) s.pc mode)⟩
  cases mode
  · exact TreeHead.image_length _
  · exact TreeHead.Cached.image_length _

-- Fixed text, entry and selected job.
#print axioms TreeHead.text
#print axioms TreeHead.Cached.text
#print axioms LeafPorts.text
#print axioms FreshForest.pre
#print axioms FreshForest.job
#print axioms inputSize
#print axioms scalar

-- Supporting specifications and polynomial certificates.
#print axioms ReaderSize
#print axioms SiteSize
#print axioms Before
#print axioms Allocation
#print axioms Selected
#print axioms Limits
#print axioms Inputs
#print axioms Uniform
#print axioms Source
#print axioms Arm
#print axioms Placed
#print axioms Instance
#print axioms Instance.Valid
#print axioms Rates
#print axioms reader_of_le
#print axioms site_of_le
#print axioms ReaderSize.cut
#print axioms Poly
#print axioms Poly.power_rate
#print axioms Poly.field
#print axioms Poly.cache
#print axioms Poly.lines
#print axioms Poly.rows
#print axioms Poly.stride
#print axioms Poly.ports
#print axioms Poly.drawSteps
#print axioms Poly.steps
#print axioms Poly.copy
#print axioms Poly.wire
#print axioms Poly.scan
#print axioms Poly.port
#print axioms Poly.clock
#print axioms Poly.address
#print axioms polynomial

-- Main results and applications.
#print axioms release
#print axioms physical
#print axioms Placed.all
#print axioms Placed.ports
#print axioms packed_run
#print axioms every_tree
#print axioms execute
#print axioms auxiliary_slot
#print axioms slot_total
#print axioms chain
#print axioms uniform_rate
#print axioms meter_rate
#print axioms Rates.actual
#print axioms Rates.linear

end CVPRelease.HeadRate
