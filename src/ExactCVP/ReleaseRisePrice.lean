import ExactCVP.ReleaseRiseSpace
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseSpineRise
import ExactCVP.ReleaseForestArgs
import ExactCVP.ReleaseRisePriceSplit

/-!
# Cost and active request bounds for a complete reverse traversal

* `release` uses the actual controller, its one relocated slot and the
  additive space contract. `from_memory` accepts physical width bounds.
* `fieldBits_eq`, `fieldBits_le` and `record_le` cover the raw first pair
  and all subsequent records. `cost_le` works for any placement and price.
* `active`, `typed` and `Active.address` give the prerequisites for each
  physical invocation. A caller proving `Slot` may use `execute_slot`.
* `Priced.receipt` and `Call.active` describe all visits leading to the
  same supported exit, including the reader's library execution.
* `uniform`, `scheduled`, `substitute` and `Rates.measured` handle arbitrary
  rate-zero factors at the two splits. `Priced.polynomial` gives a single
  row factor for time and growth and an affine final cursor width for
  fixed polynomial overheads.

Check the files with suffixes Fields, Cost, Support, Words, Request,
Visit, Run, Rate, Uniform, Access, Polynomial, Boundary, Split and then
this entry. The imported controller links one caller-supplied body.
-/

namespace CVPRelease.RisePrice

open RiseLoop
open LinftySVP.Algorithm (Program State)
open LinftySVP.Algorithm.Structured (At)
open ScalarBounds (signedBits)
open SpineLaw (rank)

variable {m n b d unit g : ℕ} {x : Input m n} {P body : Program} {entry : State}

/-- A joint cost, support and execution theorem. The filter split d is
independent of x.d, the address of the first chronological record. -/
theorem release (h : Start x entry) (cache : CacheFor x) (w : Bounds x b)
    (pc : entry.pc.size ≤ b) (hl : body.length.size ≤ b) (high : 265 ≤ x.firstFree)
    (ok : GridSolve.allowed x.A d x.variance = true)
    (site : At P entry.pc (program body entry.pc))
    (step : RiseSpace.Single x P body entry unit g) :
    x.fieldBits ≤ fields b ∧
    RiseLoop.cost x body unit entry.pc ≤ (unit+1)*poly b ∧
    (∀ j (hj : j+1 < x.frames.length) xs u, Request x P entry unit j hj xs u →
      free u.mem ≤ x.firstFree + n*g → Active x d b g j hj xs u) ∧
    ∃ μ, Priced x P body entry d b unit g μ ∧
      Paid P entry ((unit+1)*poly b) (x.dist 0)
        (fun xs z k => Receipt x P body entry d b unit g ⟨xs,z,k⟩) μ ∧
      μ.map (fun e => readRows (rank x.A x.variance) e.state.mem) =
        RecPlan.build RecPlan.fair n (6 + Regime.logarithm n) x.A x.t x.variance := by
  have c : Conditions x entry d b := ⟨h,cache,w,pc,ok⟩
  obtain ⟨μ,p⟩ := execute c high hl site step
  exact ⟨c.fields,p.cost,fun _ _ _ _ r le => active c r le,μ,p,p.paid,p.readback⟩

/-- A variant with physical scalar and cache widths, including the
unreduced seed at offsets one and two. The old 164 is unrestricted.
Only the cache diagonal equations link this memory to the basis. -/
theorem from_memory (h : Start x entry) (cache : CacheFor x)
    (hm : m ≤ b) (hn : n ≤ b)
    (scalars : ∀ i ∈ [162,163,166,217], signedBits (entry.mem i) ≤ b+1)
    (resident : Edge.RegionFits entry.mem x.a (CacheRAM.cells n) b)
    (num : signedBits (entry.mem (x.d+1)) ≤ b+1)
    (den : signedBits (entry.mem (x.d+2)) ≤ b+1)
    (high : 265 ≤ (entry.mem 217).toNat) (ok : GridSolve.allowed x.A d x.variance = true)
    (site : At P entry.pc (program body entry.pc)) (host : P.length.size ≤ b)
    (step : Slot x P body entry d b unit g) :
    ∃ μ, Priced x P body entry d b unit g μ := by
  have col := scalars 162 (by decide)
  have scale := scalars 163 (by decide)
  have addr := scalars 166 (by decide)
  have endAt := scalars 217 (by decide)
  have ptr : entry.mem 217 = (x.firstFree : ℤ) := h.output.cursor
  rw [h.metadata.columns,signed_eq] at col
  rw [h.metadata.denominator,signed_eq] at scale
  rw [h.metadata.cache,signed_eq] at addr
  rw [ptr,signed_eq] at endAt
  rw [ptr,Int.toNat_natCast] at high
  have w : Bounds x b := ⟨hm,hn,Nat.le_of_succ_le_succ col,Nat.le_of_succ_le_succ scale,
    Nat.le_of_succ_le_succ addr,Nat.le_of_succ_le_succ endAt,
    inputBits_of_memory h resident num den⟩
  obtain ⟨_,pc,hl⟩ := placement site
  exact execute_slot ⟨h,cache,w,pc.trans host,ok⟩ high (hl.trans host) site step

#print axioms RiseLoop.boot
#print axioms SpineRise.text
#print axioms SpineRise.program
#print axioms RiseLoop.installed
#print axioms RiseLoop.program
#print axioms RiseSpace.execute
#print axioms release
#print axioms from_memory

/- Additional dependency checks for auxiliary results. -/
#print axioms signed_eq
#print axioms Bounds.records
#print axioms CacheFor.lengths
#print axioms fieldBits_of_schedule
#print axioms address_le
#print axioms work_le
#print axioms steps_le
#print axioms scan_le
#print axioms jump_le
#print axioms linear
#print axioms split_frames
#print axioms edge
#print axioms target_le
#print axioms counter_le
#print axioms Conditions.fields
#print axioms slot_le
#print axioms scan_free
#print axioms finish_free
#print axioms Call.extend
#print axioms trail_call
#print axioms fields_rate
#print axioms workBits_rate
#print axioms wordBits_rate
#print axioms addrBits_rate
#print axioms argBits_rate
#print axioms increment_le
#print axioms increment_rate
#print axioms finalBits_rate
#print axioms portBits_rate
#print axioms one_rate
#print axioms allowance_rate
#print axioms rates
#print axioms factor_rate
#print axioms factor_size
#print axioms cost_factor
#print axioms Boundary.fixture_cache
#print axioms Boundary.empty_at_one

end CVPRelease.RisePrice
