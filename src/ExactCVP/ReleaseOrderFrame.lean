import ExactCVP.ReleaseGroupEngine
import ExactCVP.ReleaseSpill
import ExactCVP.ReleaseScoreFold
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseOrderFrameStage
import ExactCVP.ReleaseOrderFrameLimits

/-!
# A two-orientation stack and descriptor frame

* `startText` stores the physical link through 257, reserves four cells,
  spills 120 through 131 and 212 at F+4, and publishes F+17 in 129.
* `betweenText` and `finishText` recover the base, store the two reply
  words and reload the bank. The first passes 173 to 129, the last to 225.
  Both leave the recovered base in 222.
* `start_runs`, `between_runs` and `finish_runs` are the memory contracts.
  The corresponding placed theorems give `Execution` at any live site,
  including exact billing, a prefix envelope and bounded writes.
* `compose` provides the three actual runs around any two supported calls.
  `end_to_end` gives the score interface, with no requirement that either
  order succeed. `execute` lifts two supplied order stages to a joint law.
* `Completed` states the order exit obligations. In particular preservation
  of 257 is separate from the high prefix in `GroupEngine.Output`.
  `Compatible.of_separate` handles rows outside the descriptor cells.
  `History.stream_iff` gives the exact condition even for aliases.
-/

namespace CVPRelease.OrderFrame

open LinftySVP.Algorithm (Memory Program State run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment fragment_length SameOutside Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

open Spec (Coeff)
open ScoreFold (StreamAt value)

variable {F p f g n w v k l : ℕ} {m a b c d : Memory} {x y : Option (Coeff n)}

theorem between_runs (r : Ready F p m a) (h : Completed p f w a b x) :
    Runs (window m f) betweenText b 49 (returnWrites .first F) (fun u =>
      Ready F f m u ∧ u 129 = (f : ℤ) ∧ u 212 = m 212 ∧ u 257 = (F : ℤ) ∧
      u F = b 183 ∧ u (F+1) = b 184 ∧ Published .first F f m b u) ∧
    PrefixIn betweenText b 49 (returnWrites .first F) := by
  obtain ⟨path, pre⟩ := return_runs .first r h
  exact ⟨path.result fun _ _ out =>
    ⟨out.ready, out.port, out.ready.quota, out.link, out.pair.tag, out.pair.ptr, out⟩, pre⟩

/-- Recover the score stream from the order history. Compatibility is
used solely for the referenced row data. -/
theorem finish_runs (r : Ready F (free F) m a) (one : Completed (free F) f w a b x)
    (mid : Published .first F f m b c) (two : Completed f g v c d y)
    (ok : Compatible F b d x y) :
    Runs (window m g) finishText d 49 (returnWrites .second F) (fun u =>
      Delivered F g (max w v) m b d u x y ∧ readPair n u = (x,y) ∧
      StreamAt (window m g) (max w v) u F [reply b x, reply d y]) ∧
    PrefixIn finishText d 49 (returnWrites .second F) := by
  obtain ⟨path, pre⟩ := return_runs .second mid.ready two
  refine ⟨path.result ?_, pre⟩
  intro u _ out
  have history : History F f g w v m a b c d u x y := ⟨r, one, mid, two, out⟩
  have done := history.deliver ok
  exact ⟨done, done.read, done.stream le_rfl le_rfl⟩

/-- All control, price and memory conclusions refer to the same branch
of the host. The stream holds in every sufficiently large score window. -/
theorem end_to_end {H : Program} {s A B C D t : State}
    (j : Journey H F f g w v k l s A B C D t x y) (ok : Compatible F B.mem D.mem x y) :
    t ∈ (run H (44+k+49+l+49) s).support ∧ t.halted = false ∧ t.pc = D.pc+49 ∧
    t.time ≤ s.time + (B.time-A.time) + (D.time-C.time) +
      fee 142 (savedBits s.mem) (addressBits g) ∧
    C.mem 129 = B.mem 173 ∧ C.mem 257 = (F : ℤ) ∧ C.mem 212 = s.mem 212 ∧
    (∀ i, 120 ≤ i → i ≤ 131 → t.mem i = s.mem i) ∧ t.mem 212 = s.mem 212 ∧
    t.mem 129 = (F : ℤ) ∧ t.mem 222 = (F : ℤ) ∧ t.mem 225 = D.mem 173 ∧
    t.mem 225 = (g : ℤ) ∧ Guest.Clean g t.mem ∧
    (∀ i, 265 ≤ i → i < F → t.mem i = s.mem i) ∧
    t.mem F = B.mem 183 ∧ t.mem (F+1) = B.mem 184 ∧
    t.mem (F+2) = D.mem 183 ∧ t.mem (F+3) = D.mem 184 ∧
    value (reply B.mem x) = x ∧ value (reply D.mem y) = y ∧
    readPair n t.mem = (GroupEngine.read n B.mem, GroupEngine.read n D.mem) ∧
    ∀ (W : Window) (r : ℕ), g ≤ W.hi → max w v ≤ r →
      StreamAt W r t.mem F [reply B.mem x, reply D.mem y] ∧
      StreamAt W r t.mem F (ScoreFold.attach t.mem F [x,y]) := by
  have out := j.deliver ok
  have mid := j.storage.between.ready
  exact ⟨j.supported, j.finish.path.live, j.finish.next, j.paid,
    mid.ptr.trans j.storage.first.frontier.symm, mid.link, mid.quota,
    out.restored.1, out.restored.2.1, out.restored.2.2.1, out.addr,
    out.cursor.trans j.storage.second.frontier.symm, out.cursor, out.clean, out.prior,
    out.left.tag, out.left.ptr, out.right.tag, out.right.ptr, out.values.1, out.values.2.1,
    by rw [out.read, out.readFirst, out.readSecond],
    fun _ _ hi wide => ⟨out.stream hi wide, out.descriptors hi wide⟩⟩

#print axioms startText
#print axioms betweenText
#print axioms finishText
#print axioms startCode
#print axioms betweenCode
#print axioms finishCode
#print axioms fee
#print axioms fixed
#print axioms lengths
#print axioms deterministic
#print axioms start_runs
#print axioms between_runs
#print axioms finish_runs
#print axioms start_placed
#print axioms between_placed
#print axioms finish_placed
#print axioms Execution.prefix_frame
#print axioms Execution.physical
#print axioms link_store
#print axioms link_load
#print axioms field_access
#print axioms save_access
#print axioms reload_access
#print axioms History.stream_iff
#print axioms compose
#print axioms end_to_end
#print axioms execute
#print axioms Boundary.signed
#print axioms Boundary.both_absent
#print axioms Boundary.only_first
#print axioms Boundary.only_second
#print axioms Boundary.both_present
#print axioms Boundary.empty_rows
#print axioms Boundary.collision

end CVPRelease.OrderFrame
