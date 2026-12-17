import ExactCVP.ReleaseCacheLeaf
import ExactCVP.ReleaseCutGram
import ExactCVP.ReleaseWindowTable
import ExactCVP.ReleaseCacheRAM
import ExactCVP.ReleaseGramRebase
import ExactCVP.ReleaseSpineRAM
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseTabSelect
import ExactCVP.ReleaseLayerCacheFirst

/-!
# Reconstructing one layer of the reverse traversal

The entry is a relocatable, deterministic 316-instruction fragment.
Register 160 holds the ambient dimension, 161 the original rank, 162
the original packed base g, 163 the positive common denominator, 164 the
incoming frontier F, and 170 the cumulative offset k.

The first 153 instructions form a separately callable prefix. At offset
7 CutGram starts from g with the actual k. At offset 93 the scale is
multiplied before the Gram return register is reused. The suffix starts
at F+k*m. Both copies of the target have m entries. At offset 153 the
unmodified CacheRAM.fullProgram starts with the suffix as its source.
No prior cache or predecessor basis is an input.

The return ports are

* 180 for the column-major suffix followed by the full target
* 181 for the product of the returned Gram scale and the original D
* 182 for the signed row-major matrix and 183 for its full target
* 184 for the contiguous current cache
* 185 for the next free address and 186 for the current rank n-k

The prefix and full executions in arbitrary hosts are given by
`prepare_release` and `release`. Their width estimates use
only the original data. The window is a proof parameter. The stronger
`runs` and `placed` interfaces also accept a dirty high tail.
`Execution.split` and `Preparation.cut` expose the intermediate states.
`Result.for_leaf` transports the actual resident cache to a chosen leaf
shape. `Execution.weight` and `Execution.select` are separate, optional
descriptor transfers. Neither runs a child or a selector.

Build the ReleaseLayerCache suffixes in this order

Code, Layout, Project, Blocks, Prepare, Runs, Cost, Placed, Split, Bridge,
Window, Select, Endpoints, Boundary, First, then this entry.
-/

namespace CVPRelease.LayerCache

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (projected scale cache Represents)
open Spec (Basis Coeff)
open RationalChart (projectOff)
open Edge (ExactRun)

variable {W : Window} {v u : Memory} {g F m n k w e : ℕ}
    {X : Data m n} {y : Column m} {D : ℤ} {A : Basis m n} {t : Fin m → ℚ}
variable {P : Program} {s z : State}
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

/-- Standalone prefix including the in-place source, all score operands,
the exact write allowance and the initialized cache call. -/
theorem prepare_release (l : Layout g F m n) (h : Input g F X y D k s.mem)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col) (hk : k ≤ n)
    (live : s.halted = false) (here : At P s.pc (prepareProgram s.pc)) :
    let T := prepareTicks m n k
    let E := prepareWrites F m n k
    let W := inputWindow F X y D k
    let d := scale X y D k
    let U := columns X y k
    let v := rhs X y k
    ∃ z, Preparation P s z F X y D k ∧
      Runs W prepareText s.mem T E (fun u => u = z.mem ∧ Ready F X y D k u) ∧
      PrefixIn prepareText s.mem T E ∧ SameOutside E s.mem z.mem ∧ WritePrefix P s T E ∧
      run P T s = PMF.pure z ∧ z.pc = s.pc+153 ∧ z.halted = false ∧
      GramRAM.Packed z.mem (F+k*m) U v ∧
      Edge.TableAt z.mem (matrix F m n) (projected X y k) ∧
      Edge.RowAt z.mem (target F m n k) v ∧ z.mem 181 = (GramCore.run X y k).denom * D ∧
      CacheRAM.Initial (pivots F m n k) (source F m k) (cacheBase F m n k) d U v z.mem ∧
      (∀ i ≤ T, ∀ b ∈ (run P i s).support, Preserved g F (pivots F m n k) X y D k s.mem b.mem) ∧
      z.time ≤ s.time + preparePrice F X y D s.pc ∧
      z.peak ≤ max s.peak (space s.mem + 2*preparePrice F X y D s.pc) := by
  intro T E W d U v
  obtain ⟨z,x⟩ := prepare_placed l h rep full hk live here
  have p := x.paid
  have a := x.ready
  exact ⟨z,x,x.runs,p.written,p.frame,p.stores,p.returned,p.pc,p.live,a.views.packed,
    a.views.mat,a.views.vec,a.ports.den,a.initial,fun _ hi _ hb => x.during l h hi hb,
    p.cost,p.peak⟩

/-- One call with a clean output frontier. There is no positivity premise
on either dimension or on the number of pivots. Every assertion below
uses the same execution, including the store witnesses and time sum. -/
theorem release (l : Layout g F m n) (h : Input g F X y D k s.mem)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col) (hk : k ≤ n)
    (tail : Guest.Clean F s.mem) (live : s.halted = false) (here : At P s.pc (program s.pc)) :
    let W := inputWindow F X y D k
    let E := writes F m n k
    let T := ticks m n k
    let C := pricePoly F.size m n (ScaledWeights.basisBits X y) (bits D) s.pc.size
    let d := (GramCore.run X y k).denom * D
    let U := columns X y k
    let v := (GramCore.run X y k).target
    let a := cacheBase F m n k
    let L := F + increment m n k
    ∃ b z, Execution P s z F X y D k ∧
      Preparation P s b F X y D k ∧ Construction P b z F X y D k ∧
      run P (prepareTicks m n k) s = PMF.pure b ∧ b.pc = s.pc+153 ∧
      At P b.pc (CacheRAM.fullProgram b.pc) ∧ run P (CacheRAM.fullTicks m (n-k)) b = PMF.pure z ∧
      Runs W text s.mem T E (fun u => u = z.mem ∧ Result F X y D k u) ∧
      Steps W text s.mem z.mem T ∧ PrefixIn text s.mem T E ∧
      run P T s = PMF.pure z ∧ z.pc = s.pc+316 ∧ z.halted = false ∧
      SameOutside E s.mem z.mem ∧ WritePrefix P s T E ∧
      (∀ i ≤ T, ∀ r ∈ (run P i s).support, r.halted = false ∧ SameOutside E s.mem r.mem ∧
        Preserved g F L X y D k s.mem r.mem ∧ Guest.Clean L r.mem) ∧
      (∀ i < T, ∀ r ∈ (run P i s).support, s.pc ≤ r.pc ∧ r.pc < z.pc) ∧
      Input g F X y D k z.mem ∧ (∀ i, 140 ≤ i → i < 180 → z.mem i = s.mem i) ∧
      (∀ i, 257 ≤ i → i < F → z.mem i = s.mem i) ∧
      Ports F m n k d z.mem ∧ z.mem 185 = ↑L ∧ Guest.Clean L z.mem ∧
      GramRAM.Packed z.mem (F+k*m) U v ∧ Edge.TableAt z.mem (matrix F m n) (projected X y k) ∧
      Edge.RowAt z.mem (target F m n k) v ∧ 0 < d ∧
      Represents U v d (Projector.image A k) (projectOff A k t) ∧
      LinearIndependent ℚ (Projector.image A k).col ∧
      CacheRAM.Materialized a (cache d U v) z.mem ∧
      WordsAt z.mem a (CacheRAM.words (cache d U v)) ∧ CacheRAM.Stores P s T a (n-k) z.mem ∧
      (∀ i ≤ n-k, z.mem (CacheRAM.cutAddress a (n-k) i) = (GramCore.run U v i).denom) ∧
      T ≤ stepPoly m n ∧ FlagImage.Local P s z C ∧
      PrefixBounds P s T (next F m n k + n)
        (width m n (ScaledWeights.basisBits X y) (bits D) + addressPoly F.size m n s.pc.size + 2) ∧
      (∃ path op, GaussRAM.PriceTrace P s z T path op ∧
        z.time = s.time + ∑ i ∈ Finset.range T, instructionCost (path i).mem (op i)) ∧
      z.time ≤ s.time + C ∧ z.peak ≤ max s.peak (space s.mem + 2*C) ∧
      ∀ extra, run P (T+extra) s = run P extra z := by
  intro W E T C d U v a L
  obtain ⟨z,out,all⟩ := placed l h rep full hk live
  have x := all P here
  have pay := x.paid
  obtain ⟨b,pre,post,stores⟩ := x.split l h rep full hk
  obtain ⟨proj,li⟩ := suffix rep full hk
  have endEq : next F m n k = L := affine ..
  have keep := preserved l h (stop := next F m n k) (by rw [affine]; omega) pay.frame
  refine ⟨b,z,x,pre,post,pre.paid.returned,pre.paid.pc,post.site,post.paid.deterministic,
    x.runs,pay.steps,pay.written,pay.returned,pay.pc,pay.live,pay.frame,pay.stores,?_,
    fun _ hi _ hr => EndLeaf.first_return pay hi hr,keep.input,keep.low,keep.prior,out.ports,
    out.ports.cursor.trans (congrArg Nat.cast endEq),endEq ▸ keep.clean tail,
    out.views.packed,out.views.mat,out.views.vec,proj.pos,proj,li,out.materialized,
    out.materialized.flat,stores,out.cut,ticks_le m hk,x.local_run hk,x.words,pay.trace,
    pay.cost,pay.peak,pay.resume⟩
  intro i hi r hr
  obtain ⟨awake,fr,kept⟩ := x.during l h hi hr
  exact ⟨awake,fr,endEq ▸ kept,endEq ▸ kept.clean tail⟩

#print axioms CutGram.cutText
#print axioms WindowTable.shapeOps
#print axioms WindowTable.transposeText
#print axioms CacheRAM.fullProgram
#print axioms projectText
#print axioms setupText
#print axioms prepareText
#print axioms prepareProgram
#print axioms text
#print axioms program
#print axioms windowProgram
#print axioms selectProgram
#print axioms clean
#print axioms size
#print axioms length
#print axioms affine
#print axioms rate
#print axioms price_le
#print axioms exact_run
#print axioms runs
#print axioms placed
#print axioms prepare_release
#print axioms Preparation.cut
#print axioms Execution.split
#print axioms release
#print axioms Result.readback
#print axioms Result.for_leaf
#print axioms Result.region
#print axioms Execution.weight
#print axioms WindowReady.cut_runs
#print axioms Execution.select
#print axioms first_zero
#print axioms rank_zero
#print axioms all_empty
#print axioms Boundary.signed_suffix
#print axioms Boundary.last_target
#print axioms Boundary.zero_offset
#print axioms Boundary.first_zero_cut

end CVPRelease.LayerCache
