import ExactCVP.ReleaseLayerOriginal
import ExactCVP.ReleaseLayerWeight
import ExactCVP.ReleaseLayerTables
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseWeightFrame
import ExactCVP.ReleaseChartPack
import ExactCVP.ReleaseLayerPriceFamily
import ExactCVP.ReleaseLayerPriceInstall
import ExactCVP.ReleaseLayerPriceReuse

/-!
# The weighted chart prefix at the old frontier

All declarations are in `CVPRelease.LayerPrice`. For a child list of length
`N`, `prefix_le` bounds `LayerTables.prefixFee` by `(N+1)*R w` from `Bounds`.
`prefix_split` keeps all one-time charges separate. `next_eq` gives the
exact increment and `capacity` bounds it by `fixed w + N*(w+5)`. The chart
starts at the weight frontier. Neither reservation starts at the forest's
future root allocation.

* `R_rate` and `S_rate` accept any scalar family of rate zero. `uniform`
  takes separate rates of the original fields and gives the two factors
  and the next pointer width. `fieldwise_rate` prices the actual family.
* `placed` accepts the original feed. `placed_of_inputs` derives the cache
  and pointer widths. `placed_dirty` permits arbitrary old destinations.
  `release` below uses only control bounds and a represented input layer.
* `original`, `replay_projection`, `canonical_projection` and
  `table_projection` supply layers from public input lengths. The priced prefix
  ends at the live successor of the copy into register 146.

Compile the ReleaseLayerPrice suffixes Space, Scale, Fee, Rate, Text, Path,
Segment, Resident, Dirty, Runs, Placed, Data, Projection, Family, Install,
Fixture, Tests, Reuse, then this entry.
-/

namespace CVPRelease.LayerPrice

open LinftySVP.Algorithm (State Program run instructionCost space)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open ForestArgs (Args)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis Coeff)
open PickScan (Fraction)
open LayerTables (plan Context prefixCode prefixFee Handoff)

variable {m k g ch G w : ℕ} {x : Args} {p : Fraction} {Q : ℚ} {D : ℤ}
    {P : Program} {s : State} {X : Data m (15*x.d+x.tail)} {y : Column m}
    {xs : List (Coeff (15*x.d+x.tail-k))}
    {A : Basis m (15*x.d+x.tail)} {t : Fin m → ℚ}

/-- A single placed execution with a scalar time budget, additive space
budget and an exact instruction-cost sum. The chart and weight descriptors
are returned unconditionally. A clean incoming tail suffices for the full
forest handoff. Neither conclusion needs a measurement of the output. -/
theorem release (h : Context x p G xs.length m k)
    (entry : Resident x X y D g ch k xs p s)
    (addr : s.mem 184 = (G:ℤ)) (cells : CacheRAM.Materialized G (cache D X y) s.mem)
    (layer : Layer A t X y D w) (c : Controls x p xs s.pc w)
    (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q)
    (site : Guest.Placed P s.pc (prefixCode s.pc)) :
    let a := plan x p G xs.length m k h
    let fee := prefixFee x p X y D g ch k G xs h s.pc
    let T := (xs.length+1)*R (expanded w)
    fee ≤ T ∧ a.next = x.f + increment m (15*x.d+x.tail) k xs.length ∧
    a.next ≤ x.f + reserve w xs.length ∧ a.next.size ≤ cursor w ∧
    ∃ z j W, Runs W text s.mem j (writes h) (fun u => u = z.mem) ∧
      PrefixIn text s.mem j (writes h) ∧ WritePrefix P s j (writes h) ∧
      SameOutside (writes h) s.mem z.mem ∧ TapeRAM.PrefixSafe P s j fee (writes h) ∧
      j ≤ fee ∧ run P j s = PMF.pure z ∧ z.pc = s.pc+760 ∧ z.halted = false ∧
      z.time ≤ s.time+fee ∧ z.peak ≤ max s.peak (space s.mem+2*fee) ∧
      (∃ states ops, GaussRAM.PriceTrace P s z j states ops ∧
        z.time = s.time + ∑ i ∈ Finset.range j, instructionCost (states i).mem (ops i)) ∧
      Published x X y D k G xs p Q h z ∧ z.mem 113 = (a.next:ℤ) ∧ z.mem 146 = (a.next:ℤ) ∧
      (Guest.Clean x.f s.mem → Handoff x X y D k G xs p Q h s z) ∧
      (∀ i ≤ j, ∀ u ∈ (run P i s).support, ∀ q, 256 < q →
        (q < x.f ∨ a.next ≤ q) → u.mem q = s.mem q) ∧
      ∀ extra, run P (j+extra) s = run P extra z := by
  intro a fee T
  have b := derive h entry layer.rep layer.full c layer.data
  obtain ⟨pay,_,z,j,W,r,_,pre,stores,frame,_,ret,pc,_,_,out,give,keep⟩ :=
    placed_dirty h entry addr cells layer.rep layer.full pos eq b site
  have shape := entry.shape c layer.data
  exact ⟨pay,next_eq h,(capacity h shape).2.2.1,(cursor_le h shape c.count).2,
    z,j,W,r.toReturn.runs le_rfl rfl,pre,stores,frame,EndLeaf.prefix_safe r,
    r.count,ret,pc,r.live,r.cost,r.peak,r.trace,out,out.next,out.free,give,keep,r.resume⟩

-- Fixed machine programs and their relationship to the existing image.
#print axioms LayerScale.text
#print axioms WeightFrame.text
#print axioms ChartPack.text
#print axioms LayerTables.prefixCode
#print axioms transfer
#print axioms initial
#print axioms buildWeights
#print axioms buildChart
#print axioms tables
#print axioms text
#print axioms image
#print axioms image_eq
#print axioms size
#print axioms clean

-- Arithmetic and uniform rates.
#print axioms S
#print axioms R
#print axioms move
#print axioms prepare
#print axioms weights
#print axioms chart
#print axioms weights_formula
#print axioms chart_formula
#print axioms expanded
#print axioms projectionWidth
#print axioms wireSize
#print axioms next_eq
#print axioms capacity
#print axioms cursor_le
#print axioms prefix_split
#print axioms prefix_le
#print axioms R_rate
#print axioms S_rate
#print axioms family_rate
#print axioms uniform
#print axioms fieldwise_rate

-- Physical guarantees and public-wire specializations.
#print axioms high_iff
#print axioms execution
#print axioms placed
#print axioms placed_dirty
#print axioms Placed.resources
#print axioms placed_of_inputs
#print axioms placed_wire
#print axioms replay_projection
#print axioms canonical_projection
#print axioms table_projection
#print axioms projected_rates
#print axioms release

-- Boundary executions.
#print axioms Tests.host
#print axioms Tests.zero_cut_empty
#print axioms Tests.full_cut_empty
#print axioms Tests.signed_children
#print axioms Tests.zero_stride
#print axioms Tests.power_pair
#print axioms Tests.large_frontier
#print axioms Tests.dirty_run

end CVPRelease.LayerPrice
