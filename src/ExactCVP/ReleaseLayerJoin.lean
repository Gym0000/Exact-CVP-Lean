import ExactCVP.ReleaseRouteKeysRAM
import ExactCVP.ReleaseEmitPairs
import ExactCVP.ReleasePeelFront
import ExactCVP.ReleaseLayerJoinArena
import ExactCVP.ReleaseLayerJoinTests

/-!
# A whole chronological layer on the signed log-cost RAM

Use `middle_run` or `root_run` for composition. The placement theorems
`middle_placed` and `root_placed` retain the stage clocks, the
actual register handoff, and the emitter's indirect-access observations.
The two specifications below project the caller-facing data at return.

## Entry

* `Entry` includes the original RouteKeysRAM input, a filled ID permutation
  at the pointer in 201, and the home, hit and scratch pointers in 207,
  209 and 221. Words 110, 111 and 112 supply new row and path bases and 2*N.
* `MiddleSpace` and `RootSpace` describe bounded, separated buffers, with
  space for u and B outputs respectively. They require 0 < N. The required width is
  the maximum of the table builder's width and the bit lengths of u and 2*N.
  `compact_middle` and `compact_root` provide consecutive layouts.
* `middle_capacity` and `root_capacity` give write sets independent of
  the keys, hit count and values of the input rows.
* The root takes B in 204 at depth zero. It saves this value in 219 and
  subtracts the remaining quota from that copy. The root scan reuses 201.
  No hit count, keys, sides, clearing, initialized destinations or result
  memory are entry parameters.

## Return

The emitter arguments in 210–218 survive, with the produced count in 212.
Both cases keep the input rows, matrix, routes and words 100–119 at every
clock. The frame covers the whole execution. The middle count in 22 is
copied before that register becomes the emitter's constant three.
`MiddleResult.first` gives first-occurrence IDs and the oriented trigger.
`MiddleResult.resident` and `next_order` interpret the new columns directly
as the next table. For packed records, `MiddleResult.layer` and
`RootResult.outputs` recover the uncompressed stream semantics.

The step bound includes key generation, sorting, scans, all adapter
instructions and emission. `compact_middle_time` and `compact_root_time`
give explicit polynomial prices without a caller-supplied arena ceiling.
The physical execution also carries a list of actual instruction charges.

## Build order

Use the ReleaseLayerJoin stem with Code, Frame, Adapter, Scan, Emit, Middle,
Root, Sizes, Cost, Placed, Physical, Reuse, Layout, Address, Arena, Fixture, Tests,
then the unsuffixed entry.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming State → CPU, Program → Image, run → execute, addressBits → addrBits

namespace CVPRelease.LayerJoin
open RouteKeysRAM (Table)

variable {W : Window} {a : Table} {p : Buffers} {N B : ℕ} {xs : List (Fin a.u)}
  {P : Image} {s : CPU}

/-- The clock witnessing the actual execution also witnesses every prefix
claim. The final coordinate table and path array are the two projections
of Peel.step, in order, with a separate triple at every occurrence. -/
theorem middle_spec (layout : MiddleSpace W a p N) (h : Entry a p N xs s.mem)
    (live : s.halted = false) (code : At P s.pc (middleCode s.pc)) :
    let ys := Peel.step a.M (Shear.order a.d a.m) (rows a) N a.j
    let E := middleWrites a p
    let A := addrBits (max W.hi (s.pc+430))
    ∃ (z : CPU) (k : ℕ),
      execute P k s = PMF.pure z ∧ z.pc = s.pc+430 ∧ z.halted = false ∧
      z.mem 212 = (ys.length : ℤ) ∧
      WordsAt z.mem p.hits (Middle.words (hits a)) ∧
      WordsAt z.mem p.newX (cw (ys.map Prod.snd)) ∧
      WordsAt z.mem p.newR (ys.map fun y => (y.1 : ℤ)) ∧
      (∀ i : Fin (hits a).length, let t := (hits a).get i
        Middle.Triple z.mem (p.hits+3*i.val) t ∧
        (∀ j : Fin a.n, z.mem (p.newX+i.val*a.n+j.val) =
          (s.mem (a.src+t.2.1.val*a.n+j.val) + s.mem (a.src+t.2.2.val*a.n+j.val)) / 2) ∧
        z.mem (p.newR+i.val) = s.mem (a.paths+t.1.val) / ((2*N : ℕ) : ℤ)) ∧
      Runs W middle s.mem (middleTicks a) E
        (fun v => v = z.mem ∧ MiddleResult a p N s.mem v) ∧
      SameOutside E s.mem z.mem ∧ PrefixIn middle s.mem k E ∧ WritePrefix P s k E ∧
      (∀ j ≤ k, ∀ v ∈ (execute P j s).support,
        SameOutside E s.mem v.mem ∧ Preserved a s.mem v.mem ∧
        RouteKeysRAM.Input a v.mem ∧ Descriptors p N v.mem) ∧
      LinftySVP.Algorithm.LinkedBounds.PrefixBounds P s k W.hi (width a N + A + 2) ∧
      RouteKeysRAM.Paid P s z k ∧ k ≤ (a.u+1)*stepRate a.n a.j a.pathBits ∧
      z.time ≤ s.time + (a.u+1)*timeRate a.n a.j a.coeffBits a.pathBits
        a.u.size (2*N).size A := by
  obtain ⟨z,k,r⟩ := middle_placed layout h live code
  have ret := r.returned
  have out := ret.value
  exact ⟨z,middleSteps a k,ret.span.run,ret.pc,ret.live,out.output.length,out.triples,
    out.output.coeff,out.output.paths,read out.emitted h.input,r.sameRun,ret.frame,
    ret.prefixIn,ret.writes,r.saved,r.small.prefix,r.charged,
    ret.bound.trans (middle_bound a le_rfl),r.time_bound a.fits_coeff a.path_bound⟩

/-- The physical debit may exceed u, and an exhausted stream may leave
unused quota. The returned path array contains the same trigger quotients
as in the middle case. For last digits they are all zero. -/
theorem root_spec (layout : RootSpace W a p N B) (h : Entry a p N xs s.mem)
    (quota : s.mem 204 = (B : ℤ)) (level : a.j = 0)
    (live : s.halted = false) (code : At P s.pc (rootCode s.pc)) :
    let ys := Peel.last a.M (Shear.order a.d a.m) (rows a) B
    let E := rootWrites a p B
    let A := addrBits (max W.hi (s.pc+438))
    ∃ (z : CPU) (k : ℕ),
      execute P k s = PMF.pure z ∧ z.pc = s.pc+438 ∧ z.halted = false ∧
      z.mem 212 = (ys.length : ℤ) ∧ z.mem 212 = s.mem 204 - z.mem 204 ∧
      (z.mem 202 = (a.u : ℤ) ∨ z.mem 204 = 0) ∧
      WordsAt z.mem p.hits (Middle.words (topHits a B)) ∧
      WordsAt z.mem p.newX (cw ys) ∧
      WordsAt z.mem p.newR ((topHits a B).map fun t => (EmitPairs.route a.R (2*N) t : ℤ)) ∧
      Runs W root s.mem (rootTicks a B) E (fun v => v = z.mem ∧ RootResult a p N B s.mem v) ∧
      SameOutside E s.mem z.mem ∧ PrefixIn root s.mem k E ∧ WritePrefix P s k E ∧
      (∀ j ≤ k, ∀ v ∈ (execute P j s).support,
        SameOutside E s.mem v.mem ∧ Preserved a s.mem v.mem ∧
        RouteKeysRAM.Input a v.mem ∧ Descriptors p N v.mem) ∧
      LinftySVP.Algorithm.LinkedBounds.PrefixBounds P s k W.hi (width a N + A + 2) ∧
      RouteKeysRAM.Paid P s z k ∧ k ≤ (a.u+B+1)*stepRate a.n a.j a.pathBits ∧
      z.time ≤ s.time + (a.u+B+1)*timeRate a.n a.j a.coeffBits a.pathBits
        a.u.size (2*N).size A := by
  obtain ⟨z,k,r⟩ := root_placed layout h quota level live code
  have ret := r.returned
  have out := ret.value
  exact ⟨z,rootSteps a B k,ret.span.run,ret.pc,ret.live,out.length,out.debit,out.stopped,
    out.triples,out.output,out.routes,r.sameRun,ret.frame,ret.prefixIn,ret.writes,r.saved,
    r.small.prefix,r.charged,ret.bound.trans (root_bound a B le_rfl),
    r.time_bound a.fits_coeff a.path_bound⟩

#print axioms saveOps
#print axioms middleCount
#print axioms rootCount
#print axioms shapeOps
#print axioms pointerOps
#print axioms arguments
#print axioms adapter
#print axioms rootAdapter
#print axioms middle
#print axioms root
#print axioms middleCode
#print axioms rootCode
#print axioms middleTicks
#print axioms rootTicks
#print axioms width
#print axioms stepRate
#print axioms unitBound
#print axioms timeRate
#print axioms middle_clean
#print axioms root_clean
#print axioms save_exact
#print axioms adapter_exact
#print axioms rootAdapter_exact
#print axioms finish
#print axioms middle_path
#print axioms root_path
#print axioms middle_run
#print axioms middle_capacity
#print axioms root_capacity
#print axioms root_run
#print axioms MiddleResult.first
#print axioms MiddleResult.resident
#print axioms MiddleResult.widths
#print axioms MiddleResult.layer
#print axioms RootResult.outputs
#print axioms RootResult.consumed
#print axioms next_order
#print axioms middle_placed
#print axioms root_placed
#print axioms MiddlePhysical.pointers
#print axioms compact_middle
#print axioms compact_root
#print axioms compact_middle_time
#print axioms compact_root_time
#print axioms middle_spec
#print axioms root_spec
#print axioms Tests.reversed
#print axioms Tests.noRows
#print axioms Tests.zeroStride
#print axioms Tests.signedRows
#print axioms Tests.zeroQuota
#print axioms Tests.clipped
#print axioms Tests.moreThanRows
#print axioms Tests.unused
#print axioms Tests.dirty
#print axioms Tests.placed
#print axioms Tests.placedRoot
#print axioms Tests.noMatches

end CVPRelease.LayerJoin
