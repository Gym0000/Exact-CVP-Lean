import ExactCVP.ReleaseOrientRelease
import ExactCVP.ReleaseKernelFee
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseTrialFold
import ExactCVP.ReleaseTrialGate
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseOrientRateObserve
import ExactCVP.ReleaseOrientRateResident
import ExactCVP.ReleaseOrientRateTimeout

/-!
# Uniform resources for the linked orientation program

* `resources` accepts separate rate-zero bounds for the row dimension,
  rational wire, list digits, PC, initial cursor and host length. All
  functions are fixed before the request, placement and machine state.
  `uniform` uses just two caller bounds and `bounds` is the scalar version.
* `room` reserves the frame, both adapter rows, both kernel increments,
  the sparse workspace and a final row. `G` is its public specialization.
  Only the bit length of this reservation enters `clockWidth`.
* `sideCost_le`, `Widths.upper_le` and `Widths.pair_le` cover exactly
  the two charged joins, the full finite range of second cursors,
  the saved words and both publications. `Widths.price_le` covers the
  branch test and both exits, including the packet and final transfer.
* `linked` selects the guest clock once. `execute` and `traced` use the
  actual placed program. `Execution.all` and `Execution.resume` keep its
  physical fuel, time, return state, row, cursor and continuation together.
  `run_at_end` observes a terminal placement. `success` adds geometry.
* `original` and `resident` recover all hot calls in public order.
  `Batch.realize` supplies placed executions and bounds their pathwise sums.
  `resident_bill` adds the search contribution to the trial bill.
  Preparing the arrays and paying for intervening code belong to the host.
-/

namespace CVPRelease.OrientRate

open CVP.Parameters (Schedule Cost Fits HasRate gamma)
open LinftySVP.Algorithm (Program State run)
open OrientFork (Request read)
open JoinEnvelope (warmSize)
open OrientLink (program limit price Return)

variable {c : Schedule} {ρ δ : ℝ}

/-- The size functions may have unrelated polynomial degrees. The
reservation uses only M (rows), W (wire) and D (digits). I, F and H
bound the three binary lengths needed for time. -/
def combine (X Y Z : Cost) : Cost := fun n L => X n L + Y n L + Z n L

/-- Uniform real clock, fuel and additive allocation. L can be any upper
bound on the original input length. The local rational instance need
only satisfy the given wire bound. No numerical address is a parameter
of either resource function. The final clause pays every supported exit
of the very same run, also when the answer is unsuccessful. -/
theorem resources (fit : Fits c ρ δ) (Z : Program) (K : ℕ)
    (M W D I F H : Cost) (hm : HasRate M 0) (hw : HasRate W 0) (hd : HasRate D 0)
    (hi : HasRate I 0) (hf : HasRate F 0) (hh : HasRate H 0) :
    let clock := fee c Z K (combine M W D) (combine I F H)
    let extra := G c (combine M W D)
    HasRate clock (1-gamma c) ∧ HasRate (fun n L => (extra n L).size) 0 ∧
    ∀ n L m (r : Request m n) (P : Program) (pc : ℕ),
      r.c = c → m ≤ M n L → (Spec.cvpBits r.B r.t).length ≤ W n L → r.inputBits ≤ D n L →
      pc.size ≤ I n L → r.F.size ≤ F n L → P.length.size ≤ H n L →
      r.u ≤ warmSize c n L → r.v ≤ warmSize c n L →
      price r P Z K pc ≤ clock n L ∧ limit r ≤ r.F + extra n L ∧
      ∀ T, Signed.Calls Z T →
      (∀ j : ℕ, 2 ≤ j → (T j : ℝ) ≤ K * (j : ℝ) ^ (3 - δ)) →
      ∀ s : State, s.pc = pc → Entry r P Z s →
      ∃ μ, Execution r P Z T K s (clock n L) (extra n L) μ ∧
        (∀ N ≥ clock n L, run P N s = μ.bind (fun e => run P (N-e.ticks) e.state)) ∧
        ∀ e ∈ μ.support, e.ticks ≤ clock n L ∧ e.state ∈ (run P e.ticks s).support ∧
          e.state.time ≤ s.time + clock n L ∧ e.state.pc = pc + (7047+32*Z.length) ∧
          r.F ≤ (e.state.mem 225).toNat ∧ (e.state.mem 225).toNat ≤ r.F + extra n L ∧
          read n e.state.mem = e.value ∧ Return r Z s e.value e.state := by
  intro clock extra
  have hb : HasRate (combine M W D) 0 := (hm.add hw).add hd
  have ha : HasRate (combine I F H) 0 := (hi.add hf).add hh
  refine ⟨fee_rate fit Z K hb ha,G_size_rate fit hb,?_⟩
  intro n L m r P pc eq rows wire digits site ptr host left right
  have d : Sizes r pc P.length (combine M W D n L) (warmSize c n L) (combine I F H n L) := by
    unfold combine
    exact ⟨⟨by omega,by omega,by omega,left,right⟩,by omega,by omega,by omega⟩
  refine ⟨price_le Z K eq d,d.toInputs.space,?_⟩
  intro T calls rate s loc entry
  obtain ⟨μ,paid⟩ := execute fit calls rate eq d.toInputs d.host d.cursor entry
  refine ⟨μ,paid,paid.resume,fun e he => ?_⟩
  obtain ⟨fuel,path,time,lo,le,_,out,_⟩ := paid.all e he
  exact ⟨fuel,path,time,out.pc.trans (by rw [loc]),lo,le,funext out.row,out⟩

-- The unchanged physical images.
#print axioms OrientLink.program
#print axioms OrientLink.slot
#print axioms OrientSwitch.program
#print axioms OrientFork.front
#print axioms OrientFork.sparse
#print axioms OrientFork.finish
#print axioms OrderPair.program
#print axioms OrderSide.program
#print axioms OrderFrame.startCode
#print axioms OrderFrame.betweenCode
#print axioms OrderFrame.finishCode
#print axioms DenseFeed.image
#print axioms GroupKernel.program
#print axioms OrientLink.length

-- Resource functions and auxiliary inequalities.
#print axioms combine
#print axioms G
#print axioms fee
#print axioms observation
#print axioms gridRoom
#print axioms gridFee
#print axioms free_cut
#print axioms cut_cap
#print axioms cap_limit
#print axioms free_limit
#print axioms size_add_rate
#print axioms size_mul_rate
#print axioms scale_rate_zero
#print axioms Widths.addr
#print axioms Widths.original
#print axioms sideCost_le
#print axioms Widths.upper_le
#print axioms Widths.actual_pair
#print axioms Widths.packet_le
#print axioms Widths.price_le
#print axioms bounds
#print axioms uniform
#print axioms price_rate
#print axioms resources

-- Execution, conditional success and public histories.
#print axioms execute
#print axioms linked
#print axioms Execution.all
#print axioms Execution.resume
#print axioms traced
#print axioms Widths.dispatch
#print axioms Widths.sparse_path
#print axioms Widths.dense_path
#print axioms run_at_end
#print axioms success
#print axioms warm
#print axioms gridFee_rate
#print axioms schedule_rate
#print axioms gridRoom_size_rate
#print axioms grid
#print axioms original
#print axioms Batch.realize
#print axioms resident
#print axioms resident_bill

-- Boundary checks.
#print axioms Boundary.relocate
#print axioms Boundary.empty
#print axioms Boundary.at_cutoff
#print axioms Boundary.one_over
#print axioms Boundary.endpoints
#print axioms Boundary.double_timeout
#print axioms Boundary.overflow
end CVPRelease.OrientRate
