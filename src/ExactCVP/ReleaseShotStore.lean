import ExactCVP.ReleaseSVPBoost
import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseShotStoreRows
import ExactCVP.ReleaseShotStoreBoundary

/-!
# Post-decode storage for a projected SVP shot

* `text` and `code` are the fixed returning store and its relocated image.
  The entry registers are 2 (flag), 12 (rank), 13 (source), 125 (positive
  remaining count) and 126 (destination). Only 20–23, 125, 126, 256 and
  the new row are writable. The return PC is the entry PC plus 18.
* `contract`, `placed_run` and `from_memory` give the structured and
  physical interfaces. `store_placed` specializes to the restored ABI.
  The local `Adaptive.Move` records the deterministic transition with
  exact ticks, successor and charge. Its `resume` and `segment` rules
  use the original host and the actual final state.
* `Returned.no_load`, `Returned.rejected_accesses`, `Returned.load_at`
  and `Returned.store_at` speak about fetched instructions at every
  supported prefix. The source on a rejected path can be arbitrary.
* `entry_of_reload` and `after_decode` link a supported decoder exit to
  the shot registers, row, prior rows, bank and next-call convention.
  `shot` packages exactly one decoder, reload and storage in a segment.
  `Shot.flag_law`, `Shot.memory_law` and `Shot.append_table` expose the
  two observation laws and the result table. `projected_shot` specializes
  this interface to the original projected basis.
* `price_bound` pays for every physical tick. For an absolute payload
  bound B, use `Fits.of_magnitude` with `ShortBits.width B`. Rejected
  observations have width zero. The counter need not fit in an address.
-/

namespace CVPRelease.ShotStore

open LinftySVP.Algorithm (Program State bits)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib (PrefixIn WordsAt)
open RSA.RAM.Lib.Compose (Runs)
open SVPBoost (Ready)

variable {P : Program} {s : State} {F p out d dest n l w : ℕ} {x : List Bool}

/-- Direct calling convention at the instruction after reload. Only a
positive flag needs any source word bound. The same witness gives the
exact structured return, the placed movement and the memory result. -/
theorem store_placed (st : Ready F p out d n s x) (high : 258 ≤ dest) (before : dest+n ≤ p)
    (left : s.mem 125 = (l : ℤ)) (ptr : s.mem 126 = (dest : ℤ)) (pos : 0 < l)
    (bit : Tags.IsBit (s.mem 2))
    (wide : s.mem 2 = 1 → ∀ i : Fin n, bits (s.mem (d+i.val)) ≤ w)
    (pl : Guest.Placed P s.pc (code s.pc)) :
    let r := Decode.observe n d s.mem
    ∃ t, Returned P F d dest l w r s t ∧
      Adaptive.Move P s t (s.pc+18) (ticks n) (price F s.pc l w n) ∧
      Runs (window F l w) text s.mem (ticks n) (writes dest n) (fun m => m = t.mem) ∧
      PrefixIn text s.mem (ticks n) (writes dest n) ∧
      WritePrefix P s (ticks n) (writes dest n) ∧ SameOutside (writes dest n) s.mem t.mem ∧
      PrefixBounds P s (ticks n) F (wordBound F s.pc l w) ∧
      Ready F p out d n t x ∧ t.mem 125 = ((l-1 : ℕ) : ℤ) ∧
      t.mem 126 = ((dest+n : ℕ) : ℤ) ∧ WordsAt t.mem dest (List.ofFn (r.getD 0)) ∧
      (s.mem 2 = 0 → NoLoad P s (ticks n)) := by
  intro r
  obtain ⟨t, h, ready⟩ := from_ready st high before left ptr pos bit wide pl
  refine ⟨t, h, h.move, h.path.runs rfl, h.pre, h.writePrefix, h.frame, h.bounds,
    ready, h.result.left, h.result.ptr, h.table, ?_⟩
  intro bad
  exact h.no_load (by simp [Decode.observe, bad])

-- Closed executable definitions and cost functions.
#print axioms initOps
#print axioms readOps
#print axioms putOps
#print axioms guarded
#print axioms body
#print axioms text
#print axioms code
#print axioms tailCode
#print axioms shotCode
#print axioms ticks
#print axioms loadTick
#print axioms storeTick
#print axioms flag
#print axioms localOp
#print axioms window
#print axioms wordBound
#print axioms price
#print axioms replyWidth
#print axioms tailPrice
#print axioms shotTicks
#print axioms shotPrice
#print axioms Boundary.host
#print axioms Boundary.broken
#print axioms Boundary.zeros
#print axioms Boundary.signed

-- Physical guarantees, composition and boundary executions.
#print axioms coinFree
#print axioms code_length
#print axioms contract
#print axioms exact_run
#print axioms price_bound
#print axioms Fits.of_magnitude
#print axioms Adaptive.Move.resume
#print axioms Adaptive.Move.segment
#print axioms placed_run
#print axioms from_memory
#print axioms store_placed
#print axioms Returned.bounds
#print axioms Returned.prefix_state
#print axioms Returned.prefix_clean
#print axioms Returned.prefix_start
#print axioms Returned.prefix_ready
#print axioms Returned.prior_rows
#print axioms Returned.accesses
#print axioms Returned.no_load
#print axioms Returned.rejected_accesses
#print axioms Returned.load_at
#print axioms Returned.store_at
#print axioms Returned.store_event
#print axioms Returned.no_load_iff
#print axioms Returned.append_table
#print axioms reject
#print axioms entry_of_reload
#print axioms after_decode
#print axioms Saved.result
#print axioms Saved.accepted
#print axioms Saved.rejected
#print axioms Saved.prior_rows
#print axioms shot
#print axioms Shot.result
#print axioms Shot.cost
#print axioms Shot.memory_law
#print axioms Shot.flag_law
#print axioms Shot.append_table
#print axioms projected_shot
#print axioms Boundary.partial_rejection
#print axioms Boundary.dirty_rejection
#print axioms Boundary.accepted_zero
#print axioms Boundary.noncanonical

end CVPRelease.ShotStore
