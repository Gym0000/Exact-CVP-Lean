import ExactCVP.ReleaseListRise
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseLayerPrice
import ExactCVP.ReleaseRootReturn
import ExactCVP.ReleaseFuelRate
import ExactCVP.ReleaseRoundStack
import ExactCVP.ReleaseListMeterHandoff
import ExactCVP.ReleaseListMeterPorts

/-!
# Uniform metering of the list spine outside the reverse traversal

* `Unit` adds the save, transfer, descent loop and final return charges.
  `Unit_rate` accepts any rate-zero scalar. `fees_le` and `price_le` work
  directly on the current definitions of the three fees.
* `fees_of_bits` accepts the measured cache size. `of_fields` uses
  pointwise signed numerator bounds. `of_wire` uses the current wire,
  four transmitted words and exponent width.
  `movement` reads the actual pointer and count before 184 is repurposed.
* `ceiling_size`, `ceiling_rate` and `ceiling_excess` separate binary
  widths from additive space. `Accepted.space` uses the first-cut saving.
* `start_library` and `finish_library` give the placed deterministic runs
  and their write frames. `release` charges the linked program, including
  readback and continuation, with one allowance for RiseLoop.cost.
* `table_fees` retains any extra width of unreduced ports. `normalized`
  handles reduced storage. `direct_raw` and `warm_raw` handle every
  physical occurrence, with arbitrary movements. `scheduled` selects
  actual pairs for accepted positions after arbitrary greedy replay.
  `Original.run` uses the public price at the original wire length.
* `Boundary.immediate` tests a complete 1099-step run with no slot call.
  `Boundary.longest`, `Boundary.powers` and `Boundary.zero_labels` check
  maximal descent, exponential counts and the two canonical warm scales.

Compile with the ReleaseListMeter stem in order Space, Rate, Fees, Run,
Machine, Wire, Grid, Handoff, Fixture, Terminal, Boundary, Ports, then
this file. All programs and machine semantics are imported unchanged.
-/

namespace CVPRelease.ListMeter

open CVP.Parameters (Cost HasRate Schedule cold hot)
open LinftySVP.Algorithm (State Program bits)
open ListSpine (Entry desc firstFee exitFee ceiling price Ready law variance)
open RootReturn (Data)
open Spec (Basis cvpBits)
open SpineBudget (basis residual)
open GridSolve (positions decode)
open FuelRate (scales)

variable {m n H g a slot grow b rise : ℕ} {D : Data m n} {s : State} {P : Program}

/-- All original scalar and address bounds are in bits except for the
two dimensions. The only additional price hypothesis concerns precisely
the reverse summand. The slot contract and its relocation are the ones
required by ListSpine.run. -/
theorem release (entry : Entry D H g a s)
    (words : Descriptor D b) (rows : m ≤ b) (rank : n ≤ b)
    (matrix : ∀ i j, bits (D.A i j).num ≤ b) (target : ∀ i, bits (D.t i).num ≤ b)
    (cur : H.size ≤ b) (cols : g.size ≤ b) (base : a.size ≤ b)
    (pos : s.pc.size ≤ b) (growth : grow.size ≤ b)
    (allow : RiseLoop.cost (desc D H g a) AuxRequest.body slot (s.pc+285) ≤ rise)
    (move : AuxRequest.Positioned) (budget : ListSpine.Budget D H g a slot grow P s)
    (site : Guest.Placed P s.pc (ListSpine.program s.pc)) :
    firstFee D H a s.pc + exitFee D H g a (ceiling D H g a grow) (s.pc+5437) ≤ Unit b ∧
    (ceiling D H g a grow).size ≤ ceilingBits b b b ∧
    ceiling D H g a grow - H ≤ excess n grow ∧
    price D H g a slot grow s.pc ≤ Unit b + rise ∧
    ∃ μ, FlagImage.Stage P s (Unit b + rise) (law D)
        (fun ys z => z.pc = s.pc+5459 ∧ Ready D H g a grow s ys z) μ ∧
      μ.map (fun e => RiseLoop.readRows (SpineLaw.rank D.A (variance D)) e.state.mem) = law D ∧
      ∀ N ≥ Unit b + rise, LinftySVP.Algorithm.run P N s =
        μ.bind fun e => LinftySVP.Algorithm.run P (N-e.ticks) e.state := by
  have h := of_fields words rows rank matrix target cur cols base pos growth
  exact ⟨fees_le entry h,h.ceiling,(ceiling_excess ..).2.1,price_le entry h allow,
    run move entry budget site h allow⟩

/-- A single allowance at the original wire length for a direct call
and either member of every warm pair. The same first occurrence supplies
the direct scale and all the inner tolerances. No successful replay,
ordering of the two positions or favorable outcome is required. -/
theorem scheduled (c : Schedule) {I J G : Cost}
    (cur : HasRate I 0) (pos : HasRate J 0) (growth : HasRate G 0) :
    let U := fun n L => wireUnit L (I n L) (J n L) (G n L)
    let C := fun n L => ceilingBits (I n L) n.size (G n L)
    HasRate U 0 ∧ HasRate C 0 ∧
    ∀ m n (B : Basis m n) (t : Fin m → ℚ) (x : Greedy.Tapes n),
      LinearIndependent ℚ B.col →
      let A := basis B x
      let L := (cvpBits B t).length
      let covers := fun (D : Data m n) (q δ : ℚ) =>
        Accepted D q δ L ∧
        ∀ H g a grow (s : State), Entry D H g a s →
          H.size ≤ I n L → s.pc.size ≤ J n L → grow.size ≤ G n L →
          fees D H g a grow s.pc ≤ U n L ∧
          (ceiling D H g a grow).size ≤ C n L ∧
          ceiling D H g a grow - H ≤ descentSpace (residual n D.d) + n*grow ∧
          ∀ slot rise, RiseLoop.cost (desc D H g a) AuxRequest.body slot (s.pc+285) ≤ rise →
            price D H g a slot grow s.pc ≤ U n L + rise
      ∀ q ∈ positions A (cold c n), ∃ u ∈ scales A (cold c n), decode u = q ∧
        (∀ site us, covers (direct site A t c us u) q 0) ∧
        ∀ v ∈ positions A (hot c n), ∃ r ∈ scales A (hot c n), decode r = v ∧
          ∀ site us w right, covers (warm site A t c us u r w right)
            v (ActualTags.tolerance c n q) := by
  intro U C
  refine ⟨wireUnit_rate cur pos growth,
    ceilingBits_rate cur (LinkRate.addressBits_rate LinkRate.rank_rate) growth,?_⟩
  intro m n B t x ind A L covers
  have before := SpineBudget.before ind t x
  have pay {D : Data m n} {q δ : ℚ} (o : Accepted D q δ L) : covers D q δ := by
    refine ⟨o,?_⟩
    intro H g a grow s entry hi hj hk
    exact ⟨o.toOriginal.fees_le entry hi hj hk,ceiling_size D g a hi le_rfl hk,
      (o.space H g a grow).2.2,fun _ _ allow => o.toOriginal.price_le entry hi hj hk allow⟩
  intro q hq
  obtain ⟨u,hu,rfl⟩ := pair_of_position hq
  refine ⟨u,hu,rfl,fun site us => pay (direct_raw (c:=c) before hu site us),?_⟩
  intro v hv
  obtain ⟨r,hr,rfl⟩ := pair_of_position hv
  exact ⟨r,hr,rfl,fun site us w right =>
    pay (warm_raw (c:=c) before (List.mem_filter.mp hu).1 hr site us w right)⟩

#print axioms RootReturn.saveText
#print axioms RootReturn.save
#print axioms DownStart.text
#print axioms DownStart.program
#print axioms DownStart.exitText
#print axioms DownStart.exitProgram
#print axioms ListSpine.descend
#print axioms RiseLoop.program
#print axioms AuxRequest.body
#print axioms AuxRequest.program
#print axioms ListSpine.program
#print axioms Unit
#print axioms Unit_rate
#print axioms ceiling_rate
#print axioms ceiling_excess
#print axioms fees_le
#print axioms price_le
#print axioms release
#print axioms scheduled
#print axioms Original.run
#print axioms original_rates
#print axioms Boundary.immediate
#print axioms Boundary.zero_labels

end CVPRelease.ListMeter
