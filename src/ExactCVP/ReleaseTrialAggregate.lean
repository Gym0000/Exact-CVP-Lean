import ExactCVP.ReleaseTrialFold
import ExactCVP.ReleaseTrialGate
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseCursorBound
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseFinishRate
import ExactCVP.ReleaseTrialAggregateSharp
import ExactCVP.ReleaseTrialAggregateSwitch

/-!
# Mixed-cost scheduling on the chronological grid

* `mixed` bounds the actual bill from a supported replay at the original
  CVP wire length. `plan_bound` and `execute` are fixed-price clients.
* `two_budgets` and `Trace.sharp` allow different numerical allocations
  and time weights, even on different copies of the same request.
  `Built.path_bound` applies directly to finite physical paths, using
  the header and the current frontier at 212, 225 or both.
* `rates` proves the uniform estimates. Only the binary length of the
  allocation bill enters the time polynomial.
* `release` builds one actual table and prices the fold from the resulting
  state. `Built.library` exposes Runs, the prefix frame and resumption.
  `History` supplies the exact physical trace for every supported exit.
* `pending` reduces the gate obligation to local visits and a close.
  The worker itself and its local contracts are parameters.

The four fees correspond to direct, hot, fallback and close. A logical
index or history is never supplied to the RAM as an extra instruction.
-/

namespace CVPRelease.TrialAggregate

open CVP.Parameters (Schedule Cost Fits HasRate alpha gamma cold hot)
open LinftySVP.Algorithm (Program State)
open LinftySVP.Algorithm.Structured (At)
open Spec (Basis Coeff cvpBits)
open Greedy (replay)
open TrialFold (bill)
open CVPRelease.Flow (Exit)
open FlagImage (Stage)

variable {c : Schedule} {ρ δ : ℝ} {m n : ℕ} {S P : Program} {U : Cost}
    {B : Basis m n} {t : Fin m → ℚ} {x : Greedy.Tapes n}
    {us : List (Coeff n)} {s : State} {q : Policy}

/-- The two original counts have separate coefficients. There is only
one fallback and one close, including when a filter accepts nothing. -/
theorem mixed (fit : Fits c ρ δ) (D H F E : Cost)
    (direct : HasRate D (1-alpha c)) (trial : HasRate H (1-gamma c))
    (fallback : HasRate F 0) (done : HasRate E 0)
    (full : LinearIndependent ℚ B.col) (t : Fin m → ℚ)
    (hx : x ∈ (Greedy.history B (Driver.rounds n) S U n).support) :
    let A := (replay B x n).basis
    let L := (cvpBits B t).length
    let a := (GridSolve.positions A (cold c n)).length
    let b := (GridSolve.positions A (hot c n)).length
    let N := GridSolve.blockSize c n * 4
    let hi := envelope c ⟨D,H,F,E⟩
    HasRate hi (1-alpha c) ∧
    hi n L = InputBounds.W L * D n L +
      (F n L + InputBounds.W L * (N * H n L)) + E n L ∧
    bill ⟨D n L,H n L,F n L,E n L⟩ a b N ≤ hi n L := by
  have prices : Timed c ⟨D,H,F,E⟩ := ⟨direct,trial,fallback,done⟩
  exact ⟨prices.rate fit,rfl,supported_bill full t hx ⟨D,H,F,E⟩ c⟩

theorem rates (fit : Fits c ρ δ) (v : Valid c q) (pc : ℕ) :
    1-alpha c < 1 ∧ HasRate (envelope c q.price) (1-alpha c) ∧
    HasRate (initial c) 0 ∧ HasRate (width c q (initial c)) 0 ∧
    (∃ r, HasRate (growth c q (initial c)) r) ∧
    HasRate (price c q (initial c)) (1-alpha c) ∧
    HasRate (combined c q pc) (1-alpha c) :=
  ⟨sub_lt_self _ fit.margins.saving,v.time.rate fit,initial_rate fit,
    v.width_rate fit (initial_rate fit),v.growth_rate fit (initial_rate fit),
    v.price_rate fit (initial_rate fit),combined_rate fit v pc⟩

/-- At every live site of the resident gate, materialize the descriptors
once. The precise fold segment and the public table-plus-fold segment
use the same distribution, shifted by exactly the table ticks. -/
theorem release (fit : Fits c ρ δ) (v : Valid c q)
    (full : LinearIndependent ℚ B.col)
    (hx : x ∈ (Greedy.history B (Driver.rounds n) S U n).support)
    (ready : Positions.Ready c B t x us s) (site : At P s.pc (TurnTable.code s.pc)) :
    let A := (replay B x n).basis
    let L := (cvpBits B t).length
    let a := lowCount A c
    let b := highCount A c
    let N := copies c n
    HasRate (combined c q s.pc) (1-alpha c) ∧
    HasRate (width c q (initial c)) 0 ∧
    ∃ z X Y f, Built c A L P s z X Y f ∧
      let F := cursor .main z
      let rs := TurnTable.read z.mem
      rs = TurnTable.requests X a Y b N ∧
      (∀ r : Tariff, total rs (r.fees n L) = bill (r.fees n L) a b N ∧
        bill (r.fees n L) a b N ≤ envelope c r n L) ∧
      exactWidth q n L a b N F ≤ width c q (initial c) n L ∧
      exactPrice q n L a b N F ≤ price c q (initial c) n L ∧
      ∀ Z T which last finish, Visits q L P s z A t c Z T which last finish →
        let law := Positions.walk A t s.mem c Z T
        ∃ μ, Recorded P q n L which last rs z (exactPrice q n L a b N F) law finish μ ∧
          Stage P s (combined c q s.pc n L) law finish
            (μ.map (Exit.after (TurnTable.ticks a b N))) ∧
          ∀ y ∈ μ.support, (cursor last y.state).size ≤ width c q (initial c) n L ∧
            cursor last y.state ≤ F + growth c q (initial c) n L := by
  intro A L a b N
  obtain ⟨z,X,Y,f,h⟩ := build full hx ready site
  have tab := h.placed.out
  obtain ⟨bits,paid⟩ := sharp_le (q := q) tab h.cap h.start
  refine ⟨combined_rate fit v s.pc,v.width_rate fit (initial_rate fit),z,X,Y,f,h,?_⟩
  intro F rs
  refine ⟨tab.read_eq,fun r => ⟨total_bill tab _, grid_bill (replay_grid full t hx) r c⟩,
    bits,paid,?_⟩
  intro Z T which last finish visits law
  obtain ⟨port,input,entry,turns⟩ := visits
  obtain ⟨μ,record⟩ := turns.sharp (a₀ := none) (s := z) tab entry
  rw [h.reference ready,port] at record
  refine ⟨μ,record,h.prepend (widen record.1 paid),?_⟩
  intro y hy
  have start : (cursor (which (TurnTable.read z.mem)) z).size ≤ initial c n L := by
    rw [port]; exact h.start
  have bounds := (record.2 y hy).bounds h.cap start
  rw [port] at bounds
  exact ⟨bounds.1,bounds.2.1⟩

-- Code and executable public bounds.
#print axioms TurnTable.text
#print axioms TurnTable.code
#print axioms body
#print axioms compile
#print axioms envelope
#print axioms slot
#print axioms initial
#print axioms width
#print axioms growth
#print axioms price
#print axioms combined
#print axioms exactWidth
#print axioms exactPrice

-- Physical and quantitative conclusions.
#print axioms mixed
#print axioms plan_bound
#print axioms execute
#print axioms two_budgets
#print axioms Trace.sharp
#print axioms Built.path_bound
#print axioms Turns.record
#print axioms Built.library
#print axioms rates
#print axioms release
#print axioms pending
#print axioms quantitative

-- Boundary clients.
#print axioms Boundary.empty_cold
#print axioms Boundary.empty_hot
#print axioms Boundary.zero_repetitions
#print axioms Boundary.zero_steps
#print axioms Boundary.multiplicity
#print axioms Boundary.separation
#print axioms Boundary.switching_path

end CVPRelease.TrialAggregate
