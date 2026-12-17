import ExactCVP.ReleaseCacheLeaf
import ExactCVP.ReleaseShearRAM
import ExactCVP.ReleaseCacheRAM
import ExactCVP.ReleaseVarianceRAM
import ExactCVP.ReleaseShearMatrixRAM
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseChartPackShared
import ExactCVP.ReleaseChartPackCycles

/-!
# Shared chart preparation at an actual cut

Compile the ReleaseChartPack suffixes Spec, Copy, Move, Frame, Variance,
Power, Diagonal, Scan, Header, Entry, Runs, Placed, Budget, Identity,
Widths, Shared, Fixture, Tests, Cycles, then this file.

* `text` has 231 instructions. `input_iff` gives the entire calling convention.
  The ratio of the integers in 212 and 213 is the variance used at this cut.
  A Euclidean normalization precedes the two descending copy loops.
* With l = 15*d+r, the first c*l words at F are row-major cache entries.
  The next c words are the corresponding target products. The following
  c words hold the diagonal, computed by a power loop and a descending
  scan. The last 2*c words are canonical variance pairs in increasing order.
* `release` locates all these arrays in one live return state. Its
  `Execution.split` identifies the actual variance stores. `Output.identity`
  gives the reader interpretation for any compatible request. After the
  descriptors change, `Shared.frame` and `Shared.request` suffice.
* `runs` and `placed` also work over dirty destinations and arbitrary caches.
  `cache_meter` relates the price to a flat cache bit bound. The only
  address parameters in `Plan.cost` are bit lengths.
-/

namespace CVPRelease.ChartPack

open LinftySVP.Algorithm (Memory bits addressBits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open Edge (ExactRun)

variable {d r c : ℕ} {a : Plan d r c} {C : Cache (15*d+r)} {W : Window}
    {s u : Memory}

open GramRebase (cache)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm (instructionCost space)

theorem input_iff : Input a C s ↔
    CacheRAM.Materialized a.g C s ∧
    WordsAt s 100 [d,r,a.j] ∧ s 113 = (a.F : ℤ) ∧
    WordsAt s 153 [(15*d+r : ℕ),a.nOrig] ∧ s 156 = (c : ℤ) ∧
    s 210 = (a.g : ℤ) ∧ WordsAt s 212 [a.num,a.den] := by
  simp only [wordsAt_cons,wordsAt_nil,and_true]
  constructor
  · intro h
    exact ⟨h.cache,⟨h.dim,h.rest,h.level⟩,h.cursor,⟨h.rank,h.orig⟩,h.cut,h.base,h.num,h.den⟩
  · rintro ⟨h,⟨x,y,z⟩,f,⟨n,o⟩,k,g,u,v⟩
    exact ⟨h,x,y,z,f,n,o,k,g,u,v⟩

/-- Separation follows automatically from the supplied clean frontier.
The denominator is a positive word at the far end of the cache. -/
theorem below_frontier {l g F : ℕ} {B : Cache l}
    (h : CacheRAM.Materialized g B s) (clean : Guest.Clean F s) :
    g+CacheRAM.cells l ≤ F := by
  have lt : CacheRAM.denominator g l < F := by
    by_contra! ge
    have eq := (clean _ ge).symm.trans h.den
    exact h.positive.ne eq
  unfold CacheRAM.denominator CacheRAM.predecessors CacheRAM.diagonals CacheRAM.targets at lt
  unfold CacheRAM.cells
  omega

variable {m : ℕ} {D : ℤ} {X : GramCore.Data m (15*d+r)} {t : GramCore.Column m}
    {P : Program} {z : State}

/-- The same fuel witnesses placement, prefix stores, the charge and the
return. Compatibility is quantified after the run, so neither the program
nor the execution witnesses depend on the future tree or its matrix. -/
theorem release (h : Input a (cache D X t) z.mem) (frontier : Guest.Clean a.F z.mem)
    (num : 0 < a.num) (den : 0 < a.den) (live : z.halted = false)
    (site : At P z.pc (image z.pc)) :
    let B := cache D X t
    let l := 15*d+r
    let T := a.cost B z.pc
    ∃ y k, Execution a B P z y k ∧
      Runs (a.window B) text z.mem (ticks a B) (writes a) (Output a B) ∧
      run P k z = PMF.pure y ∧ y.pc = z.pc+231 ∧ y.halted = false ∧
      PrefixIn text z.mem k (writes a) ∧ WritePrefix P z k (writes a) ∧
      SameOutside (writes a) z.mem y.mem ∧
      (∀ j ≤ k, ∀ v ∈ (run P j z).support, Frame a B z.mem v.mem) ∧
      CacheRAM.Materialized a.g B y.mem ∧ Guest.Clean a.next y.mem ∧
      y.mem 113 = ((a.F+c*l+4*c : ℕ) : ℤ) ∧ y.mem 155 = (a.F : ℤ) ∧
      y.mem 157 = ((a.F+c*l+2*c : ℕ) : ℤ) ∧ y.mem 158 = (a.stride B : ℤ) ∧
      WordsAt y.mem a.F (zm (ShearRAM.cacheLines B a.hk)) ∧
      WordsAt y.mem (a.F+c*l) (vw (ShearRAM.cacheTargets B a.hk)) ∧
      WordsAt y.mem a.pairs (pairWords a B) ∧
      Shared a B y.mem ∧ Edge.RegionFits y.mem a.F (c*l+4*c) (4*a.H B+1) ∧
      k ≤ stepBudget l a.J a.rawBits (cacheBits B) ∧ y.time ≤ z.time+T ∧
      y.peak ≤ max z.peak (space z.mem+2*T) ∧ FlagImage.Local P z y T ∧
      (∃ states ops, GaussRAM.PriceTrace P z y k states ops ∧
        y.time = z.time + ∑ i ∈ Finset.range k, instructionCost (states i).mem (ops i)) ∧
      (∀ extra, run P (k+extra) z = run P extra y) ∧
      ∀ q : EndLeaf.Request d r m c, Compatible a D X t q →
        Identity a B q y.mem ∧ (∀ i, 0 < (a.fields B).q i) ∧
        ∀ M : CVP.BinaryFiber.Maps (15*d) r, Identity a B {q with M := M} y.mem := by
  intro B l T
  obtain ⟨y,k,e⟩ := placed h live site
  have o := e.output
  have f := e.finalFrame
  obtain ⟨count,time,localRun⟩ := e.polynomial
  have price : fee a B z.pc ≤ T := fee_le ..
  have peak := e.paid.peak.trans
    (max_le_max le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_left 2 price) _))
  have ptr : a.pairs = a.F+c*l+2*c := by
    unfold Plan.pairs Plan.delta Plan.target
    rw [two_mul,Nat.add_assoc]
  exact ⟨y,k,e,e.paid.runs e.paid.count o,e.paid.returned,e.paid.pc,e.paid.live,
    e.paid.written,e.paid.stores,e.paid.frame,e.prefixFrame,f.cache,f.clean frontier,
    o.next.trans (congrArg Nat.cast a.next_eq),o.base,o.ptr.trans (congrArg Nat.cast ptr),
    o.stride,o.lines,o.targets,o.pairs,o.shared,o.region,count,time,peak,localRun,e.paid.trace,
    e.paid.resume,fun _ b => ⟨o.identity b,b.positive (a.positive num den),o.all_matrices b⟩⟩

-- Closed executable texts and relocation.
#print axioms canonical
#print axioms copyText
#print axioms header
#print axioms powerText
#print axioms diagText
#print axioms entryText
#print axioms VarianceRAM.text
#print axioms publishOps
#print axioms text
#print axioms image

-- Contracts, physical execution, resource accounting and reuse.
#print axioms input_iff
#print axioms below_frontier
#print axioms clean
#print axioms text_size
#print axioms image_length
#print axioms copy_runs
#print axioms diagonal_runs
#print axioms variance_runs
#print axioms runs
#print axioms placed
#print axioms Execution.prefixFrame
#print axioms Execution.polynomial
#print axioms Execution.uniform
#print axioms ticks_eq
#print axioms fee_eq
#print axioms fee_le
#print axioms cache_meter
#print axioms Output.bounds
#print axioms Output.region
#print axioms Output.identity
#print axioms Output.all_matrices
#print axioms Shared.frame
#print axioms Shared.request
#print axioms Identity.batch
#print axioms release

-- Boundary executions.
#print axioms Tests.zero_cut
#print axioms Tests.empty
#print axioms Tests.signed_full
#print axioms Tests.partial_cut
#print axioms Tests.cycle

end CVPRelease.ChartPack
