import ExactCVP.ReleaseListHeaders
import ExactCVP.ReleaseHotFrames
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseHeaderFeeBoundary

/-!
# Uniform fees for the fixed LIST headers and the two hot frames

Build the files with stem `ReleaseHeaderFee` in order, starting with
`Bounds`, `Rate`, `Hot`, and `Boundary`, then this file.

* `price_le` and `total_le` are numerical inequalities before execution.
  `price_le_of_frontier` replaces six address widths by comparisons with
  the frontier. `hot_price_le` specializes this to both hot layouts.
* `Head_rate`, `Over_rate`, `endpoints_rate` and `uniform` give bounds at
  the original size indices. `price_rate` and `total_rate` apply directly
  to families of the concrete bills.
* The corollaries below retain the installed texts, actual clocks and
  prefix frames. The arithmetic bounds do not require their machine inputs.
-/

namespace CVPRelease.HeaderFee

open LinftySVP.Algorithm (Program State run space)
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open ListHeaders (Variant Args View code text ticks writes)
open HotFrames (Slot Rows Pair Receipt wordBound left right)

variable {W m n : ℕ} {P : Program} {s : State}

/-- At any live placement, the same budget bounds the deterministic run
and every prefix. No cleanliness premise is needed for this header. -/
theorem header_execution {v : Variant} {a : Args} {d : View}
    (sizes : Sizes W m n a d s.pc) (input : ListHeaders.Input v m n a d s.mem)
    (live : s.halted = false) (site : Guest.Placed P s.pc (code v s.pc)) :
    ∃ y, ListHeaders.Placed v m n a d P s y ∧
      Runs (ListHeaders.window m n a d) (text v) s.mem (ticks v) (writes v)
        (fun u => u = y.mem ∧ ListHeaders.Result v m n a d s.mem u) ∧
      PrefixIn (text v) s.mem (ticks v) (writes v) ∧ SameOutside (writes v) s.mem y.mem ∧
      DenomRAM.Billed P s y (ticks v) ∧ FlagImage.Local P s y (Head W) ∧
      TapeRAM.PrefixSafe P s (ticks v) (Head W) (writes v) := by
  have bound := price_le v sizes
  obtain ⟨y, done⟩ := ListHeaders.placed input live site
  refine ⟨y, done, done.library, done.prefixIn, done.frame, done.bill,
    ⟨⟨ticks v, (ListHeaders.ticks_le ..).trans bound, done.deterministic⟩,
      done.local_run.time.trans (Nat.add_le_add_left bound _), done.live⟩, ?_⟩
  intro j hj z hz
  obtain ⟨running, frame, time, peak, mem⟩ := done.prefix_safe j hj z hz
  exact ⟨running, frame, by omega, by omega, by omega⟩

variable {F H q B C : ℕ} {L R : Slot} {tag : Spec.Coeff n} {p r : PMF (Rows n)}

/-- Remove the two guest clock differences from the exact path bill.
Each caller block is priced in its own actual pre-execution memory. -/
theorem block_charge_le {e : Flow.Exit (Pair n)} {a z u b t : State} {i j : ℕ}
    (words : HotFrames.Words W s.mem) (height : H.size ≤ W)
    (trace : Receipt L R P s m F H q (wordBound H s.mem) B C tag e a z u b t i j) :
    Clear.blockCharge left.enter s.mem + Clear.blockCharge left.leave z.mem +
      Clear.blockCharge right.enter u.mem + Clear.blockCharge right.leave t.mem ≤ Over W := by
  have bill := trace.clock
  have actual := trace.actual
  have bound := frame_cost_le (wordBound_le words height) height
  omega

/-- Preserve the two guest laws and the exact six intervals on every path.
The receipt supplies `Receipt.library` for all four Runs and PrefixIn proofs,
and `Receipt.prefixes` for the corresponding physical write frames. -/
theorem frames_execution (words : HotFrames.Words W s.mem) (height : H.size ≤ W)
    (input : HotFrames.Input m F q tag s.mem) (pos : 0 < n) (room : F + 18 ≤ H)
    (live : s.halted = false) (site : Guest.Placed P s.pc (HotFrames.program L R s.pc))
    (first : HotFrames.LeftSlot L P s m F H q (wordBound H s.mem) B tag p)
    (second : HotFrames.RightSlot L R P s m F H q (wordBound H s.mem) B C tag p r) :
    let T := B + C + Over W
    ∃ ρ, HotFrames.Execution L R P s m F H q (wordBound H s.mem) B C tag p r ρ ∧
      FlagImage.Stage P s T (HotFrames.ordered p r) (HotFrames.Done L R s m F H q tag) ρ ∧
      (∀ N ≥ T, run P N s = ρ.bind fun e => run P (N - e.ticks) e.state) ∧
      ∀ e ∈ ρ.support, e.state.peak ≤ TapeRAM.baseline s + 2*T ∧
        space e.state.mem ≤ TapeRAM.baseline s + 2*T ∧
        SameOutside (HotFrames.changed F (HotFrames.free e.state.mem)) s.mem e.state.mem ∧
        ∃ a z u b t i j, Receipt L R P s m F H q (wordBound H s.mem) B C tag e a z u b t i j ∧
          Clear.blockCharge left.enter s.mem + Clear.blockCharge left.leave z.mem +
            Clear.blockCharge right.enter u.mem + Clear.blockCharge right.leave t.mem ≤ Over W := by
  intro T
  have bound := total_le words height B C
  obtain ⟨ρ, path, _, _, _, paths⟩ := HotFrames.release input pos room live site first second
  have segment := path.stage.segment.weaken bound
  refine ⟨ρ, path, ⟨segment, path.stage.law, ?_⟩, segment.resume, ?_⟩
  · intro e he
    obtain ⟨post, time⟩ := path.stage.post e he
    exact ⟨post, time.trans (Nat.add_le_add_left bound _)⟩
  · intro e he
    obtain ⟨_, _, _, _, peak, mem, frame, _, a, z, u, b, t, i, j, trace⟩ := paths e he
    rw [HotFrames.total_eq] at bound
    have grow := Nat.add_le_add_left (Nat.mul_le_mul_left 2 bound) (TapeRAM.baseline s)
    exact ⟨peak.trans grow, mem.trans grow, frame, a, z, u, b, t, i, j, trace,
      block_charge_le words height trace⟩

#print axioms ListHeaders.text
#print axioms ListHeaders.code
#print axioms HotFrames.Frame.put
#print axioms HotFrames.Frame.take
#print axioms HotFrames.program
#print axioms Head
#print axioms Over
#print axioms price_le
#print axioms total_le
#print axioms uniform
#print axioms header_execution
#print axioms block_charge_le
#print axioms frames_execution

end CVPRelease.HeaderFee
