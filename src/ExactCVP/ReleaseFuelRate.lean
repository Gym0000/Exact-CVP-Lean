import ExactCVP.ReleaseListFuel
import ExactCVP.ReleaseFinishRate
import ExactCVP.ReleaseGridArgs
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseFuelRateWorst
import ExactCVP.ReleaseFuelRateBoundary
import ExactCVP.ReleaseFuelRatePolynomial

/-!
# The complete 790-instruction returning list caller

* `caller` uses the original ListFuel entry and price. `release` and
  `placed` permit arbitrary old workspace. `relocated` constructs entries
  at any PC, even with a dirty cap register. `cost` and `capacity` are
  executable upper bounds evaluated on incoming data alone. `polynomial`
  gives the degree-nine certificate for the common price multiplier.
* `Front.library`, `Front.prefixes` and the suffix's `FinishRate.Path`
  give the Text contracts. `Path.billed` identifies the exact cost sum at
  every tick of the linked program. `Placed.access` bounds actual operands,
  including indirect data. `Placed.reclaim` permits using the first free
  word after the returned list or the full reservation in register 248.
* `scales_eq`, `actual_pair`, `tolerance_ports`, `cold_call` and `hot_call`
  use the unnormalized stored pairs. `Issued.widths` and `Issued.normalized`
  cover the posted and normalized widths. `single_rates` prices one call.
* `chronological` identifies the scheduled laws. `slots` expands each
  ordered pair into two list requests per trial for blockSize times four
  trials. The pure zero competitor consumes no list request.
* `grid_schedule` and `original_schedule` handle all supported realizations,
  including prefixes. `Physical.pair` identifies the readbacks at both
  indexed occurrences of a tag draw. `dense_schedule` supplies an example
  allocation for every realization without any initial memory premise.
* `original_rates` and `worst_rate` price the executable envelope and
  the actual worst-case elapsed clocks. `Physical.link` and `linked_rates`
  allow arbitrary stochastic host work between returns, with a separate
  bound on that work. Storage growth needs only a bound on its bit length.

All sizes in the grid theorems refer to the rank and CVP wire length
before greedy preprocessing. No solver correctness premise is used.
-/

namespace CVPRelease.FuelRate

open LinftySVP.Algorithm (Program State run)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open CVP.Parameters (Schedule Cost HasRate Fits alpha)
open Spec (Basis Coeff cvpBits)
open ForestInput (moving)
open Finset (range)

variable {m n p a d x y N P f g : ℕ} {A B : Basis m n} {t : Fin m → ℚ}
  {us xs : List (Coeff n)} {plan : CorrSpace.Plan} {b q : ℤ} {s : State} {H : Program}

/-- Executable list specification via the existing selection by occurrence IDs. -/
def answer (c : Call) :=
  CleanList.programByIds c.A c.t (GridSolve.decode (c.x,c.y))
    (RationalChart.Exact.div (RationalChart.Exact.integer c.b) (RationalChart.Exact.integer c.q))
    c.d c.a c.us c.raw

theorem answer_eq (c : Call) : answer c = c.result := by
  rw [answer,GridSolve.decode_eq,RationalChart.Exact.div_eq,
    RationalChart.Exact.integer_eq,RationalChart.Exact.integer_eq]
  rfl

/-- The cap field of the incoming plan is irrelevant, even to the
mathematical cost, the exact frontier and the executable upper bounds. -/
theorem ignore_cap (c : Call) (junk : ℕ) :
    let d := {c with plan := {c.plan with cap := junk}}
    d.tail = c.tail ∧ d.price = c.price ∧ cost d = cost c ∧
    d.endAt = c.endAt ∧ capacity d = capacity c ∧ answer d = answer c :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Entry point using the original unbundled instance. The same host
state supplies both polynomial and exact-price bounds, the output table
and the clean cursors. The clean hypothesis belongs to ListFuel.Start.
Use release for a completely dirty arena. -/
theorem caller (entry : ListFuel.Start plan A t us xs p a d x y b q s)
    (here : Guest.Placed H s.pc (ListFuel.program s.pc)) :
    let c : Call := ⟨m,n,plan,A,t,us,xs,p,a,d,x,y,b,q,s.pc⟩
    let out := Lists.finish A t ((x:ℚ)/y) ((b:ℚ)/q) d a us xs
    let price := ListFuel.price plan A t us xs p a d x y b q s.pc
    ∃ z k, Return c H s z k (workspaceBits c) (cost c) ∧
      run H k s = PMF.pure z ∧ DenomRAM.Billed H s z k ∧
      k ≤ z.time - s.time ∧ z.time - s.time ≤ price ∧ price ≤ cost c ∧
      z.pc = s.pc+790 ∧ z.halted = false ∧
      WritePrefix H s k (footprint c) ∧ SameOutside (footprint c) s.mem z.mem ∧
      FlagBank.Before plan.free s.mem z.mem ∧ Arrays c z.mem ∧
      z.mem 41 = (out.length : ℤ) ∧ z.mem 218 = (c.dest : ℤ) ∧
      z.mem 248 = (c.endAt : ℤ) ∧ TrimRAM.readRows n z.mem = out ∧
      out = answer c ∧ Edge.TableAt z.mem (z.mem 218).toNat out.get ∧
      out.length ≤ 2^(a+18*d) ∧ out.length ≤ c.kept.length ∧ c.kept.length ≤ xs.length ∧
      (z.mem 218).toNat + out.length*n ≤ (z.mem 248).toNat ∧
      (z.mem 248).toNat ≤ capacity c ∧
      Guest.Clean ((z.mem 218).toNat + out.length*n) z.mem ∧
      Guest.Clean (z.mem 248).toNat z.mem ∧
      ∀ more, run H (k+more) s = run H more z := by
  intro c out price
  obtain ⟨z,k,ret,_,_⟩ := release (of_start (c := c) entry rfl) here
  have path := ret.path
  have eq : out = c.result := c.result_eq.symm
  have r := path.readback
  have clean := path.reclaim entry.tail
  rw [r.1,Int.toNat_natCast] at clean
  rw [eq]
  exact ⟨z,k,ret,path.law,path.bill,path.price.1,path.price.2,ret.price,path.pc,path.live,
    path.writes,path.frame,path.before,path.arrays,r.1,r.2.1,r.2.2.1,path.out.rows,
    (answer_eq c).symm,r.2.2.2.1,c.bounded.1,c.lengths.1,c.lengths.2,
    clean.1,clean.2.1,clean.2.2.1,clean.2.2.2,path.resume⟩

variable {st : CVPBase.LLLState m n} {S : Program} {U : Cost} {sch : Schedule}
    {tags : Tags n} {sites : ℕ → Site} {roots : ℕ → List (Coeff n)} {F : ℕ → ℕ}
    {hosts : ℕ → Program} {start : ℕ → State}

/-- All prefixes simultaneously, including a prefix ending after just
one side of a pair. A separately supplied time allowance E pays the
intervening work. It is added once to the list budget. -/
theorem original_schedule (ok : Regime.Valid sch n) (ind : LinearIndependent ℚ B.col)
    (state : st ∈ (Greedy.law B (Driver.rounds n) S U).support)
    (move : us ∈ (moving st.basis RecPlan.fair (NetCall.service S U) sch 4).support)
    (scan : Scan st.basis t sch us tags sites roots N)
    (alloc : Allocation (calls st.basis t sch us tags sites roots) F N P f g)
    (load : ∀ i < N, Loaded (calls st.basis t sch us tags sites roots i) (start i))
    (here : ∀ i < N, Guest.Placed (hosts i) (start i).pc (ListFuel.program (start i).pc)) :
    let L := (cvpBits B t).length
    let C := calls st.basis t sch us tags sites roots
    let W := originalBits sch n L P f g
    ∃ z ticks, GridExecution st.basis t sch us tags sites roots L P f g N F hosts start z ticks ∧
      (∀ i < N, Return (C i) (hosts i) (start i) (z i) (ticks i) W ((C i).weight * unit W) ∧
        ((z i).mem 248).toNat.size ≤ W ∧ ((z i).mem 218).toNat.size ≤ W ∧
        ((z i).mem 41).toNat.size ≤ W ∧
        TrimRAM.readRows n (z i).mem =
          Slot.value st.basis t sch us (roots i) (turn st.basis sch tags i)) ∧
      ∀ j ≤ N, (F j).size ≤ W ∧
        (∑ i ∈ range j, ticks i) ≤ ∑ i ∈ range j, elapsed start z i ∧
        (∑ i ∈ range j, elapsed start z i) ≤ worst sch n L P f g ∧
        worst sch n L P f g ≤ originalPrice sch n L P f g ∧
        (∑ i ∈ range j, (C i).price) ≤ originalPrice sch n L P f g ∧
        ∀ extra : ℕ → ℕ, ∀ E, (∑ i ∈ range N, extra i) ≤ E →
          (∑ i ∈ range j, (elapsed start z i + extra i)) ≤ originalPrice sch n L P f g + E := by
  intro L C W
  obtain ⟨z,k,h⟩ := grid_schedule ok ind state move scan alloc load here
  refine ⟨z,k,h,?_,?_⟩
  · intro i hi
    obtain ⟨ret,f,d,r,_⟩ := h.read hi
    exact ⟨ret,f,d,r,(h.physical.values hi).1⟩
  · intro j hj
    have sums := h.prefix_cost hj
    have seen := h.observed ok ind state move hj
    exact ⟨sums.2.2.2,seen.1,seen.2,worst_le ..,sums.2.2.1,
      fun extra _ bound => (h.with_gaps extra bound hj).2⟩

/-- Sharp individual, repeated and complete rates. The placement width
includes the basis source for single calls. In the scan it need only
bound PCs, since the initial cursor and allocation gaps pay for sources. -/
theorem rates {ρ δ : ℝ} {PC Init G E : Cost} (fit : Fits sch ρ δ)
    (pc : HasRate PC 0) (init : HasRate Init 0)
    (gap : HasRate (fun n L => (G n L).size) 0) (other : HasRate E (1-alpha sch)) :
    let W := fun n L => originalBits sch n L (PC n L) (Init n L) (G n L)
    let time := fun n L => worst sch n L (PC n L) (Init n L) (G n L)
    let price := fun n L => originalPrice sch n L (PC n L) (Init n L) (G n L)
    HasRate (fun n L => directPrice sch n L (PC n L) (Init n L)) (directExponent sch) ∧
    HasRate (fun n L => hotPrice sch n L (PC n L) (Init n L)) (hotExponent sch) ∧
    HasRate (fun n L => 2 * repetitions sch n * hotPrice sch n L (PC n L) (Init n L))
      (CVP.Parameters.beta sch + hotExponent sch) ∧
    HasRate W 0 ∧ HasRate (fun n L => wordBits (W n L)) 0 ∧
    HasRate time (directExponent sch) ∧ HasRate price (directExponent sch) ∧
    HasRate (fun n L => time n L + E n L) (1-alpha sch) ∧
    HasRate (fun n L => price n L + E n L) (1-alpha sch) := by
  intro W time price
  obtain ⟨first,second,_⟩ := single_rates fit pc init
  obtain ⟨width,words,sharp,released⟩ := original_rates fit pc init gap
  obtain ⟨actual,all⟩ := worst_rate fit pc init gap other
  exact ⟨first,second,(repetitions_rate fit).mul second,width,words,actual,sharp,all,
    released.add other⟩

-- Fixed machine code and executable specifications.
#print axioms CorrFuel.text
#print axioms CorrFuel.code
#print axioms ListFuel.ops
#print axioms CorrSpace.spaceText
#print axioms CorrectionLoop.save
#print axioms CorrPass.prepText
#print axioms CorrBatch.program
#print axioms CleanSetup.text
#print axioms ListReturn.program
#print axioms ListFuel.program
#print axioms GridArgs.toleranceText
#print axioms answer
#print axioms cost
#print axioms capacity
#print axioms originalBits
#print axioms originalPrice

-- The linked contract, observation and uniform estimates.
#print axioms deterministic
#print axioms Front.library
#print axioms Front.prefixes
#print axioms FinishRate.Path.library
#print axioms FinishRate.Path.prefixes
#print axioms Path.billed
#print axioms Placed.access
#print axioms Placed.reclaim
#print axioms Placed.retain
#print axioms ignore_cap
#print axioms caller
#print axioms release
#print axioms polynomial
#print axioms relocated
#print axioms cold_call
#print axioms hot_call
#print axioms Physical.pair
#print axioms dense_schedule
#print axioms original_schedule
#print axioms physical_rates
#print axioms linked_rates
#print axioms worst_rate
#print axioms rates

-- Boundary executions.
#print axioms Boundary.cutoff
#print axioms Boundary.sparse128
#print axioms Boundary.zero_stride
#print axioms Boundary.zero_rank
#print axioms Boundary.unequal

end CVPRelease.FuelRate
