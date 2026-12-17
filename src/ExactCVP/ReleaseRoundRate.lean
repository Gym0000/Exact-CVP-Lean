import ExactCVP.ReleaseRoundRun
import ExactCVP.ReleaseTrialTable
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseFinishRate
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseRoundRateBoundary

/-!
# Original-input rates for the 103-instruction round overhead

* `uniform` and `exact_rates` separate the numerical time allowances
  from the five width bounds in `Limits`. `independent_growth` accepts
  any exponents for numerical majorants of the initial address and
  the direct, paired and fallback increments.
* `reserve` sets the endpoint to the initial frontier plus the sum on
  the actual script. `ready_meter` identifies it and `RoundImage.costAll`
  with the executable formulas `frontier` and `exactPrice` at the four
  returned numerical ports. `committed` identifies the ordered actions.
* `original` gives the rates and bounds before any implementation
  hypotheses. `from_arrays` works at the more general core interface.
* `release` specializes the live handoff to `TrialTable.Ready`. It
  requires four scorer port equalities, placement and the two paid
  branch contracts. `installed` discharges placement inside the compiled
  prefix. `with_table` includes the preceding 57-instruction writer at
  any placement. Its execution certificate supplies the writer's Runs,
  prefix and frame guarantees.

The prices are upper bounds on machine time and fuel. The equalities
are for the charged formulas. No successful draw or favorable branch,
additional memory initialization, or final cursor estimate is required.
-/

namespace CVPRelease.RoundRate

open CVP.Parameters (Schedule Cost HasRate Fits alpha beta)
open LinftySVP.Algorithm (Program State)
open RoundImage (Branches program)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open FlagImage (Stage)

variable {m n X pc : ℕ} {c : Schedule} {ρ δ : ℝ} {p : Limits} {b : Branches}
    {P : Program} {s z : State} {A B : Basis m n} {t : Fin m → ℚ}
    {x : Tapes n} {us : List (Coeff n)}

/-- A local branch proof can use smaller per-entry prices. Widening
its two stages does not change the core or its allocation contract. -/
theorem calls_mono {r : RoundImage.Core m n} {D H D' H' : ℕ}
    (calls : RoundImage.Calls P r b pc D H) (hd : D ≤ D') (hh : H ≤ H') :
    RoundImage.Calls P r b pc D' H' := by
  constructor
  · intro rs d F v y i hi entry loc site arg margin
    obtain ⟨μ,paid⟩ := calls.direct rs d F v y i hi entry loc site arg margin
    exact ⟨μ, SearchFork.weaken paid hd⟩
  · intro rs d F v y i j hi hj entry loc site arg cold margin
    obtain ⟨μ,paid⟩ := calls.paired rs d F v y i j hi hj entry loc site arg cold margin
    exact ⟨μ, SearchFork.weaken paid hh⟩

/-- The price and high-water calculation apply before execution, even
when the saved scorer ports have not yet been justified. In this
version the caller can choose all five width bounds independently. -/
theorem original (fit : Fits c ρ δ) (rates : Rates c p) (b : Branches) (pc : ℕ) :
    HasRate (topBits c p) 0 ∧ HasRate (overhead c p b pc) (beta c) ∧
    HasRate (price c p b pc) (1-alpha c) ∧
    ∀ {m n} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n} {us : List (Coeff n)}
      {s : State}, LinearIndependent ℚ A.col → TrialTable.Ready c A t x us s →
    ∀ (Z : Program) (T : ℕ → ℕ) (w : ℕ) (g : TrialFold.Fees) (D H : ℕ),
    let L := (cvpBits A t).length
    let r := tableCore c A t x s Z T w g
    let q := reserve r
    w ≤ p.width n L → (s.mem 212).toNat.size ≤ p.floorBits n L →
    g.direct.size ≤ p.directBits n L → g.trial.size ≤ p.trialBits n L →
    g.fallback.size ≤ p.fallbackBits n L → D ≤ p.direct n L → H ≤ p.trial n L →
    q.top = (s.mem 212).toNat + ((TurnTable.read s.mem).map (TrialFold.fee g)).sum ∧
    q.floor + q.charge q.script ≤ q.top ∧
    q.top.size ≤ topBits c p n L ∧
    RoundImage.costAll q b pc 0 0 ≤ overhead c p b pc n L ∧
    RoundImage.costAll q b pc D H ≤ price c p b pc n L ∧ Prices c p r b pc L D H := by
  refine ⟨topBits_rate fit rates, overhead_rate fit rates b pc, price_rate fit rates b pc, ?_⟩
  intro m n A t x us s full h Z T w g D H L r q hw hf hd hh hz du hv
  have counts := (accepted c A t x s Z T w g).replay_counts full t
  have sizes : Sized p r L := ⟨hw,hf,hd,hh,hz⟩
  have paid := prices counts sizes b pc du hv
  have top := (readback r b pc D H h.image.out).2.2.1
  exact ⟨top, room r, paid.top, paid.control, paid.time, paid⟩

/-- Combined uniform price when entering at the table writer. -/
def combinedPrice (c : Schedule) (p : Limits) (b : Branches) (pc : ℕ) : Cost :=
  fun n L => TurnTable.timeBudget (TrialTable.capacity c n L)
    (initialBits c n L - 8) (ShortBits.width pc) + price c p b (pc+57) n L

theorem combinedPrice_eq (c : Schedule) (p : Limits) (b : Branches) (pc n L : ℕ) :
    combinedPrice c p b pc n L = TrialTable.price c pc n L + price c p b (pc+57) n L := by
  rw [combinedPrice, initialBits_eq, TrialTable.pointers, Nat.add_sub_cancel, ShortBits.width_eq]
  rfl

theorem combined_rate (fit : Fits c ρ δ) (rates : Rates c p) (b : Branches) (pc : ℕ) :
    HasRate (combinedPrice c p b pc) (1-alpha c) :=
  ((TrialTable.rate fit pc).add (price_rate fit rates b (pc+57))).mono
    fun n L => (combinedPrice_eq c p b pc n L).le

theorem ScorePorts.preserve (ports : ScorePorts s) (e : TrialTable.Execution B c us X P s z) :
    ScorePorts z := by
  have high := e.arrays.frontier
  have keep (j : ℕ) (a : 165 ≤ j) (d : j ≤ 241) (ne : j ≠ 212) :
      z.mem j = s.mem j :=
    e.placed.path.frame j (by rw [TurnTable.mem_writes]; omega)
  cases ports
  constructor <;> rw [keep _ (by decide) (by decide) (by decide),
    keep _ (by decide) (by decide) (by decide)] <;> assumption

/-- The writer and consumer can be paid consecutively in the same
host. The branch implementations are needed at the actual returned
state only. The marginal is the walk on the pre-writer memory. -/
theorem with_table (full : LinearIndependent ℚ A.col) (entry : Positions.Ready c A t x us s)
    (ports : ScorePorts s) (here : s.pc = pc)
    (site : Guest.Placed P pc (TrialTable.program pc ++ program b (pc+57)))
    (Z : Program) (T : ℕ → ℕ) (D H V G J : Cost) :
    let L := (cvpBits A t).length
    let B := (replay A x n).basis
    let p := tableLimits c D H V G J
    ∃ z, TrialTable.Execution B c us (s.mem 131).toNat P s z ∧
      TrialTable.Ready c A t x us z ∧ z.pc = pc+57 ∧ ScorePorts z ∧
      ∀ a e : ℕ, a.size ≤ G n L → e.size ≤ J n L →
      Bodies P b (pc+57) c A t x z Z T D H V a e →
      ∃ μ, Stage P s (combinedPrice c p b pc n L) (Positions.walk B t s.mem c Z T)
        (SearchFork.reached (pc+57+(program b (pc+57)).length) L
          (topBits c p n L) (replay A x n).change) μ := by
  intro L B p
  have placed : Guest.Placed P s.pc (TrialTable.program s.pc) := by
    rw [here]
    exact Compile.placed_left site
  have next := Compile.placed_right site
  rw [TrialTable.program_length] at next
  obtain ⟨z,paid,loc,ready,act,law⟩ := TrialTable.execute full entry placed
  rw [here] at paid loc
  have saved := ports.preserve act
  obtain ⟨high,old⟩ := stored_of_ports full ready saved V
  refine ⟨z,act,ready,loc,saved,?_⟩
  intro a e ha he calls
  obtain ⟨_,_,_,_,_,done,_⟩ := on_ready full ready high old loc next ha he calls
  rw [combinedPrice_eq, ← law Z T]
  exact done.before paid

-- The fixed images, their composition and the executable meters.
#print axioms RoundImage.program
#print axioms body
#print axioms TrialTable.compile
#print axioms TrialTable.text
#print axioms ShortBits.width
#print axioms InputBounds.publicLength
#print axioms pcBits
#print axioms operandAt
#print axioms inspectAt
#print axioms branchAt
#print axioms jumpAt
#print axioms scoreAt
#print axioms finishAt
#print axioms feesAt
#print axioms total
#print axioms trials
#print axioms frontier
#print axioms exactPrice
#print axioms plusBits
#print axioms growthBits
#print axioms topBits
#print axioms limitsAt
#print axioms overhead
#print axioms price
#print axioms initialBits
#print axioms tableLimits
#print axioms allocation
#print axioms combinedPrice
#print axioms Boundary.fixture
#print axioms Boundary.images
#print axioms Boundary.large

-- Core-indexed specifications carry the imported semantic types.
#print axioms RoundImage.Core
#print axioms RoundImage.costAll
#print axioms RoundImage.handoff
#print axioms paired
#print axioms reserve
#print axioms tableCore
#print axioms seed
#print axioms Bodies

-- Exact identities, monotonicity and bounds.
#print axioms size_max
#print axioms operand_eq
#print axioms inspect_eq
#print axioms branch_eq
#print axioms directJump_eq
#print axioms scoreFee_eq
#print axioms finishFee_eq
#print axioms fees_eq
#print axioms costAll_eq
#print axioms costAll_script
#print axioms split_cost
#print axioms operand_mono
#print axioms branch_mono
#print axioms inspect_mono
#print axioms scoreFee_mono
#print axioms finishFee_mono
#print axioms directJump_mono
#print axioms fees_mono
#print axioms total_mono
#print axioms costAll_mono
#print axioms Rates.of_le
#print axioms copies_rate
#print axioms trials_rate
#print axioms Accepted.of_arrays
#print axioms Accepted.positions
#print axioms Accepted.counts
#print axioms Accepted.replay_counts
#print axioms Counts.paired_le
#print axioms supported_counts
#print axioms script_length
#print axioms charge_eq
#print axioms endpoint
#print axioms exactPrice_eq
#print axioms frontier_mono
#print axioms exactPrice_mono
#print axioms room
#print axioms least
#print axioms reserve_base
#print axioms start
#print axioms plusBits_le
#print axioms growth_le
#print axioms top_le
#print axioms cursor_le
#print axioms independent_growth
#print axioms width_rate
#print axioms plusBits_rate
#print axioms growthBits_rate
#print axioms topBits_rate
#print axioms operand_rate
#print axioms square_rate
#print axioms inspect_rate
#print axioms branch_rate
#print axioms directJump_rate
#print axioms scoreFee_rate
#print axioms finishFee_rate
#print axioms limitsAt_rates
#print axioms fees_rate
#print axioms price_eq
#print axioms overhead_rate
#print axioms direct_rate
#print axioms paired_rate
#print axioms price_rate
#print axioms prices
#print axioms costAll_le
#print axioms uniform
#print axioms exact_rates

-- The committed table, conditional physical handoff and original wire.
#print axioms meter
#print axioms from_ports
#print axioms ready_meter
#print axioms readback
#print axioms table_input
#print axioms accepted
#print axioms committed
#print axioms at_offset
#print axioms table_prices
#print axioms initialBits_eq
#print axioms table_rates
#print axioms seed_width
#print axioms seed_prices
#print axioms arrays_high
#print axioms filtered_width
#print axioms ScoreData.data
#print axioms table_layout
#print axioms retained
#print axioms Retained.layout
#print axioms Retained.change
#print axioms Retained.scale
#print axioms Retained.score_bounds
#print axioms Retained.score
#print axioms stored_of_ports
#print axioms seed_base
#print axioms ready_start
#print axioms Return.resume
#print axioms reached_mono
#print axioms stage_mono
#print axioms return_of_stage
#print axioms handoff
#print axioms from_arrays
#print axioms on_ready
#print axioms release
#print axioms installed
#print axioms image_length
#print axioms calls_mono
#print axioms original
#print axioms combinedPrice_eq
#print axioms combined_rate
#print axioms ScorePorts.preserve
#print axioms with_table

-- Boundary proofs.
#print axioms Boundary.empty_left
#print axioms Boundary.no_pairs
#print axioms Boundary.carry
#print axioms Boundary.large_width
#print axioms Boundary.large_growth
#print axioms Boundary.relocation
#print axioms Boundary.mixed
#print axioms Boundary.duplicate_table

end CVPRelease.RoundRate
