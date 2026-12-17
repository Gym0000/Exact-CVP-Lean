import ExactCVP.ReleaseMatrixDraw
import ExactCVP.ReleaseLeafPorts
import ExactCVP.ReleaseForestArgs
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseTreeHeadSupport

/-!
# Charged nonempty tree head

The program stops at the first instruction of the prospective LeafBatch.
The caller supplies the nine forest fields in 100–103, 113, 116–119
and nine persistent words in 150–158. The chain of calls saves the old
counters, draws a uniform binary map, copies the physical results and
performs the actual 35-instruction LeafPorts setup. No initialization of
scratch or free storage is assumed.

* `release` uses the direct image, size 165. For arbitrary compatible
  logical requests use `Family.release`. Its earlier data are common to
  every outcome and only their contents and validity are hypotheses.
* For a single fixed reader, `stage_necessary` proves that the unchanged
  rational rows at 155 can serve every outcome only for an empty cut
  or an empty rectangle. The condition is sufficient by `readyRows_iff`.
  The inclusive sums, scalar stride and variance pairs are independent
  of the map by `shared` and `pairs_eq`.
* `Cached.release` works at every cut and dimension with one fixed reader.
  The shared chart at 155 consists of the first c integer projection
  lines and their c target entries. The 308-instruction image runs
  ShearRAM on those lines and the sampled shear, writing the rational
  reverse rows at the returned frontier. The tape base follows them.
  `Cached.payload_independent` proves that all earlier data are common.
* `Joint.stage`, `Joint.support` and `Joint.possible` couple the law, CPU,
  costs and readback. `Delivery.prepared` gives the actual LeafPorts
  execution and Runs judgment. `Delivery.ports_read` exposes the producer
  words. `Kept.bank`, `Kept.raw` and `Kept.concat` recover the routing and
  concatenation data without relying on scratch after LeafBatch starts.

Build the ReleaseTreeHead suffixes Code, Input, Wire, Run, Cost, Rows,
CacheCode, CacheInput, CacheRun, CacheLaw, CacheCost, Trace, Packed,
Handoff, Spec, Boundary, Mixed, Family, Example and Support in order,
then this entry.
-/

namespace CVPRelease.TreeHead

open LinftySVP.Algorithm (Memory State Program bits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open EndLeaf (Request)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open scoped ENNReal

variable {d r D c : ℕ} {a : Args} {q : Request d r D c} {M : Maps (15*d) r}
    {m u v : Memory} {P : Program} {s t z : State}

/-- The original ABI at a fixed reader. Its remaining row requirement
is stated just once, for the template reader. No random array is assumed. -/
theorem release (h : Entry a q s.mem)
    (room : a.rows + c*(2+2*(15*d+r)) ≤ a.p)
    (rows : WordsAt s.mem a.rows q.base.leaf.problem.rows)
    (sharedRows : c = 0 ∨ d = 0 ∨ r = 0)
    (live : s.halted = false) (site : At P s.pc (image s.pc)) :
    let E := writes (a.draw d r)
    let price := polynomial a q s.pc
    ∃ ret : Maps (15*d) r → State,
      Joint a q (a.bases d r) (s.pc+130) (stepBound a q) price E P s
        (TapeRAM.exits (CVP.Poisson.uniform (Maps (15*d) r)) ret (ticks a q)) ∧
      run P (ticks a q) s = (MatrixDraw.law d r).map ret ∧
      PrefixIn text s.mem (ticks a q) E ∧ WritePrefix P s (ticks a q) E ∧
      TapeRAM.PrefixSafe P s (ticks a q) price E ∧
      (∀ M, (ret M).pc = s.pc+165 ∧ (batch a q M s.pc).Valid ∧
        (batch a q M s.pc).Input (ret M).mem ∧
        (ret M).mem 163 = ((a.draw d r).raw : ℤ) ∧ read d r (ret M) = M ∧
        (ret M).mem 227 = (ret M).mem 113 ∧ (ret M).mem 229 = (ret M).mem 118 ∧
        (ret M).mem 100 = s.mem 103) ∧
      ∀ more, run P (ticks a q+more) s = (MatrixDraw.law d r).bind
        (fun M => run P more (ret M)) := by
  intro E price
  have ready := (readyRows_iff room h.valid.full).mpr ⟨rows,sharedRows⟩
  obtain ⟨_,_,_,ret,e,stage,law,pre,safe,_⟩ := spec h ready live site
  refine ⟨ret,Joint.of_stage (Flow.exact_run law (ticks_le h.valid)) stage ?_,
    law,pre,e.written,safe,fun M => ?_,e.resume⟩
  · intro x hx
    obtain ⟨M,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    exact e.trace M
  · have post := e.post M
    exact ⟨post.pc,post.valid,post.input,post.rawPtr,post.readback,
      post.ports.regs.free.trans post.resident.pointers.free.symm,
      post.ports.regs.mat.trans post.resident.pointers.shear.symm,
      post.input.count.trans h.header.count.symm⟩

namespace Cached

/-- General fixed reader. Only the M field varies in the logical request.
A placement with a nonzero PC and an arbitrary continuation works even
when different matrices take different times in the rational reductions. -/
theorem release (h : Entry a q s.mem) (chart : Chart a q s.mem)
    (live : s.halted = false) (site : At P s.pc (image s.pc)) :
    let E := writes a d r c
    let price := polynomial a q s.pc
    ∃ ret lengths, Joint a q (bases a d r c) (s.pc+273) (stepBound a q) price E P s
        (exits a q ret lengths) ∧
      (∀ M, (ret M).pc = s.pc+308 ∧ (batch a q M s.pc).Valid ∧
        (batch a q M s.pc).Input (ret M).mem ∧
        (ret M).mem 163 = ((a.draw d r).raw : ℤ) ∧ read d r (ret M) = M ∧
        (ret M).mem 228 = (ret M).mem 113 ∧
        (ret M).mem 227 = (ret M).mem 113 + ((c*(2+2*(15*d+r)) : ℕ) : ℤ) ∧
        (ret M).mem 229 = (ret M).mem 118 ∧ (ret M).mem 100 = s.mem 103) ∧
      ∀ n ≥ stepBound a q, run P n s = (MatrixDraw.law d r).bind
        (fun M => run P (n-ticks a q (lengths M)) (ret M)) := by
  intro E price
  obtain ⟨_,_,_,_,_,ret,lengths,e,stage,resume,_⟩ := spec h chart live site
  refine ⟨ret,lengths,Joint.of_stage e.segment stage ?_,fun M => ?_,resume⟩
  · intro x hx
    obtain ⟨M,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    exact e.trace M
  · have post := e.post M
    have ptr := post.resident.pointers
    exact ⟨post.pc,post.valid,post.input,post.rawPtr,post.readback,
      post.ports.regs.rows.trans ptr.free.symm,
      by rw [ptr.free,← Nat.cast_add]; exact post.ports.regs.free,
      post.ports.regs.mat.trans ptr.shear.symm,post.input.count.trans h.header.count.symm⟩

end Cached

/-- Construct a request from actual reader data without a caller-supplied
map. In particular the packed input, placement and uniform coupled exit
are simultaneously realizable over arbitrary old memory. -/
theorem with_reader (A : Spec.Basis D (15*d+r)) (cut : c ≤ 15*d+r)
    (target : Fin D → ℚ) (Q : ℚ) (orig i : ℕ) (xs : List (Fin (15*d+r-c) → ℤ))
    (pos : 0 < xs.length) (full : LinearIndependent ℚ A.col) (variance : 0 < Q)
    (rank : 0 < orig) (a : Args) (old : Memory) (base pc clock peak : ℕ)
    (hi : 257 < base) (site : At P pc (Cached.image pc)) :
    let q := reader A cut target Q orig i a.j xs pos
    let x := packed a q base (c*(15*d+r)+c)
    ∃ m, Entry x q m ∧ Cached.Chart x q m ∧ Dirty x old m ∧
      let s := {LinftySVP.Algorithm.init m with pc := pc, time := clock, peak := peak}
      ∃ μ, Joint x q (Cached.bases x d r c) (pc+273) (Cached.stepBound x q)
        (Cached.polynomial x q pc) (Cached.writes x d r c) P s μ := by
  intro q x
  have valid : Valid a q := ⟨rfl,full,variance,rank⟩
  obtain ⟨m,entry,chart,dirty⟩ := Cached.packed_input a q old hi valid
  refine ⟨m,entry,chart,dirty,?_⟩
  intro s
  obtain ⟨_,_,joint,_⟩ := Cached.release (s := s) entry chart rfl site
  exact ⟨_,joint⟩

#print axioms save
#print axioms wire
#print axioms text
#print axioms image
#print axioms Cached.setupOps
#print axioms Cached.text
#print axioms Cached.image

#print axioms text_size
#print axioms Cached.text_size
#print axioms forest_header
#print axioms shared
#print axioms pairs_eq
#print axioms Entry.replace
#print axioms Cached.payload_independent
#print axioms Cached.Chart.replace
#print axioms Kept.bank
#print axioms Kept.raw
#print axioms Kept.concat
#print axioms Delivery.ports_read
#print axioms Joint.mass
#print axioms Joint.possible
#print axioms Execution.delivery
#print axioms Cached.Execution.delivery
#print axioms polynomial_bound
#print axioms Cached.polynomial_bound
#print axioms Cached.scan_runs
#print axioms prefixIn
#print axioms Family.prefixIn
#print axioms Family.release
#print axioms readyRows_iff
#print axioms stage_necessary
#print axioms spec
#print axioms Cached.spec
#print axioms release
#print axioms Cached.release
#print axioms with_reader
#print axioms Boundary.at_minimum
#print axioms Boundary.rectangular
#print axioms Boundary.mixed_needs_rows
#print axioms Boundary.positive_cut
#print axioms Family.Example.positive

end CVPRelease.TreeHead
