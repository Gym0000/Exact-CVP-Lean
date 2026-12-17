import ExactCVP.ReleaseRoundRun
import ExactCVP.ReleaseTurnStack
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseOrientRelease
import ExactCVP.ReleaseRoundStackLocal
import ExactCVP.ReleaseRoundStackTests

/-!
# Saving the round across both physical trial slots

* `program` is the original round with a 119-instruction push and pop at
  each branch. The two workers are arbitrary functions from PCs to programs.
  `sites` and `slots` extract placements from any containing program.
* `mem_bank` characterizes all 37 saved registers. The signed parent at
  257 occupies the first cell, followed by these words at offsets 1 to 37.
  The current arguments pass through the push. They can die in the worker.
* `Direct` and `Paired` specify the two local stochastic stages. `Start`
  supplies the actual worker placement, input memory and post-push cursor.
  `Output` requires agreement at 257 and on the high interval below that
  cursor only at exit, plus the resident result and clean frontier.
  Growth in the round includes the 38 cells. `allocate` converts a bound
  measured from the first free cell above the frame.
* `trial` retains both paid paths. `Trial.library`, `Trial.access` and
  `Trial.account` give the library runs, effective addresses and clocks.
  `calls` discharges both caller contracts, including the direct join PC.
* `handoff` returns the exact chronological law at the common transport.
  `release` also reads the selected row out of physical memory and gives
  the continuation equation for arbitrary observation budgets.
-/

namespace CVPRelease.RoundStack

open LinftySVP.Algorithm (Program State Memory bits run)
open RoundImage (Core Branches)
open Spec (Coeff)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)

variable {m n pc d D H w : ℕ} {P : Program} {s : State} {r : Core m n} {b : Branches}

/-- Count only the trials that actually use a worker slot. -/
def visits (r : Core m n) :=
  r.refs.xs.length + r.refs.xs.length * r.refs.ys.length * r.refs.N

/-- A bound using an external binary size estimate. No precondition on
old scratch, argument registers or the initial incumbent is needed. -/
theorem total_bound (parent : bits (r.source 257) ≤ w)
    (words : ∀ i, RoundImage.fixed i → bits (r.source i) ≤ w)
    (b : Branches) (pc D H : ℕ) :
    total r b pc D H ≤ RoundImage.costAll r (branches b) pc D H +
      visits r * (2 * sideBound r w) := by
  have cmp := fee_le parent words 0
  unfold fee at cmp
  rw [total_eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

/-- Register 202 is the physical source pointer for the transport. -/
def read (n : ℕ) (u : Memory) := Edge.rowView u (u 202).toNat n

theorem read_eq {y : Coeff n}
    (h : SearchFork.Output r.inputLength r.top.size r.change y s) :
    read n s.mem = y := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ptr, _, _, data⟩ := h.place
  rw [read, ptr, Int.toNat_natCast]
  exact funext data

/-- The selected row has the chronological law on the actual machine.
The first two conclusions locate the worker code even if a slot is unvisited. -/
theorem release (start : RoundImage.Start r pc s) (site : Guest.Placed P pc (program b pc))
    (table : TurnTable.Result r.refs.X r.refs.xs.length r.refs.Y r.refs.ys.length r.refs.N d
      r.source)
    (cold : Direct P r b.direct (directPC pc) D)
    (hot : Paired P r b.paired (pairedPC b pc) H) :
    Guest.Placed P (pc+155) (b.direct (pc+155)) ∧
    Guest.Placed P (pc+394+directLength b pc) (b.paired (pc+394+directLength b pc)) ∧
    ∃ μ : PMF (Exit (Coeff n)),
      Stage P s (total r b pc D H) (RoundImage.law r)
        (SearchFork.reached (pc+579+directLength b pc+pairedLength b pc)
          r.inputLength r.top.size r.change) μ ∧
      μ.map (fun e => read n e.state.mem) = RoundImage.law r ∧
      ∀ N ≥ total r b pc D H, run P N s = μ.bind fun e => run P (N-e.ticks) e.state := by
  obtain ⟨left, right⟩ := slots site
  rw [paired_eq] at right
  obtain ⟨μ, stage⟩ := handoff start site table cold hot
  have addr : pc + (program b pc).length = pc+579+directLength b pc+pairedLength b pc := by
    rw [length]; omega
  rw [addr] at stage
  refine ⟨left, right, μ, stage, ?_, stage.segment.resume⟩
  rw [← stage.law]
  exact Flow.bind_on fun e he => congrArg PMF.pure (read_eq (r := r) (stage.post e he).1.2)

#print axioms bank
#print axioms push
#print axioms pop
#print axioms pushCode
#print axioms popCode
#print axioms slot
#print axioms popPC
#print axioms wrap
#print axioms branches
#print axioms program
#print axioms directPC
#print axioms pairedPC
#print axioms directLength
#print axioms pairedLength
#print axioms bank_length
#print axioms frame_end
#print axioms steps
#print axioms push_length
#print axioms pop_length
#print axioms wrap_length
#print axioms wrap_end
#print axioms split
#print axioms mem_bank
#print axioms sites
#print axioms slots
#print axioms length
#print axioms direct_eq
#print axioms paired_eq
#print axioms jump_eq
#print axioms hot_eq
#print axioms score_eq
#print axioms done_eq
#print axioms raw
#print axioms source_le
#print axioms address_le
#print axioms bank_width
#print axioms Start.room
#print axioms Output.enlarge
#print axioms enter
#print axioms leave
#print axioms Trial.library
#print axioms Trial.access
#print axioms Trial.account
#print axioms Trial.back
#print axioms calls
#print axioms handoff
#print axioms total_eq
#print axioms total_bound
#print axioms read_eq
#print axioms release
#print axioms Boundary.erased
#print axioms Boundary.clear
#print axioms Boundary.destinations
#print axioms Boundary.length
#print axioms Boundary.emptyLaw
#print axioms Boundary.signed
#print axioms Boundary.short
#print axioms Boundary.relocation
#print axioms Boundary.rank_zero

end CVPRelease.RoundStack
