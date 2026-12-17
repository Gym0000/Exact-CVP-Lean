import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseOrientProgram
import ExactCVP.ReleaseDenseCoeffProgram
import ExactCVP.ReleaseScoreFoldAccess
import ExactCVP.ReleaseScoreFoldTest

/-!
# A paid first minimum over optional resident coefficient rows

All three entries return live. They are closed LinftySVP texts with no
indirect stores. Registers 210–213 hold m, n and the bases of the canonical
cleared matrix and target. The caller supplies these arrays. Width w covers
their integer entries and the coordinates of each incoming present row.
All data regions start at or above 258 and end at or before H, exclusively.
Read-only regions can overlap. Widening via inputs_wire and Paid.wire_price
uses the original wire length and only logarithmic address widths.

* updateText takes the pointer in 214 and its flag in 215. The optional
  incumbent occupies 216 (flag), 217 (pointer), and 218 (cleared key).
  When 216 is zero its payload is unrestricted. The 48-instruction fragment
  uses 3 ticks for a miss, scoreTicks + 7 for a first hit and scoreTicks + 6
  for each subsequent hit. Register 220 is scalar scratch.
  See update_exact, update_contract, update_from_memory and update_release.
  The absence proof absent_charge needs only the zero flag and live placement.
* streamText uses 221 as count and 222 as the base of two-word descriptors
  in chronological order, each flag followed by its optional row pointer.
  It initializes an empty cache and returns 221 zero and 222 past the table.
  See loop_exact, chronological, stream_contract and stream_release.
* pairText initializes its own count and unrolls two updates from empty.
  Register 222 addresses two descriptors. Only for two misses must 223 point
  at n zero words. The total pointer 217 then names that row and 216 stays
  zero. See pair_contract, pair_placed, Combined.read and orient_run.

The exact paths include every indirect observation and the real write
prefix. Paid retains the exact run equation, caller-selected placement,
live return, prefix bounds, frame and charge. No scratch word needs an
entry bound or initialization. See Test.signed_stream and the four pair
tests for concrete executions with arbitrary ambient memory.
-/

namespace CVPRelease.ScoreFold

open LinftySVP.Algorithm (Memory Program State bits run)
open LinftySVP.Algorithm.Structured (At fragment SameOutside testState testState_pc Op
  transfer transfer_mem transfer_pc run_transfer)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log rowView)
open ScoreRAM
open Spec (Basis Coeff)
open CVPBase.Distance (key squared denominator)

variable {m n p q d w H L : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {P : Program} {v : State} {a c : Reply n}

/-- The update contract and its actual result in a surrounding program.
The optional history is a proof parameter only. It can include arbitrarily
many misses and repeated or tied rows. -/
theorem update_release (h : Inputs (window H w m n) p q w B t v.mem)
    (old : Winner (window H w m n) w B t a v.mem)
    (cand : Candidate (window H w m n) w c v.mem)
    (live : v.halted = false) (code : At P v.pc (updateProgram v.pc)) (limit : v.pc+48 ≤ L) :
    Runs (window H w m n) updateText v.mem (updateTicks m a c) updateWrites
      (Updated (window H w m n) p q w B t a c v.mem) ∧
    PrefixIn updateText v.mem (updateTicks m a c) updateWrites ∧
    ∃ b, Paid H L w m n P v b 48 (updateTicks m a c) updateWrites (updateLog p q B t a c) ∧
      Updated (window H w m n) p q w B t a c v.mem b.mem ∧
      ∀ past, First B t past a →
        FirstRead B t (past ++ [c]) v.mem b.mem ∧
        readWinner n b.mem = Tiny.pick B t ((replies (past ++ [c])).filterMap id) ∧
        readWinner n b.mem = DenseCoeff.choose B t (replies (past ++ [c])) := by
  obtain ⟨runs, pre, _⟩ := update_contract h old cand (window_fits ..)
  obtain ⟨b, paid, done⟩ := update_placed h old cand live code limit
  refine ⟨runs, pre, b, paid, done, fun _ past => ?_⟩
  exact ⟨first_read done.winner (past.snoc c) (done.frame.mono sub_client),
    done.winner.chronological (past.snoc c)⟩

/-- The physical stream client on an arbitrary list of optional replies.
The number of scalar calls in the charged bound is the filtered length. -/
theorem stream_release (rs : List (Option (Coeff n)))
    (h : Inputs (window H w m n) p q w B t v.mem)
    (ds : StreamAt (window H w m n) w v.mem d (attach v.mem d rs))
    (count : v.mem 221 = (rs.length : ℤ)) (addr : v.mem 222 = (d : ℤ))
    (live : v.halted = false) (code : At P v.pc (streamProgram v.pc)) (limit : v.pc+63 ≤ L) :
    let k := (rs.filterMap id).length
    ∃ b, Paid H L w m n P v b 63
        (5 + 13*rs.length + (scoreTicks m n + 2)*k + (if 0 < k then 1 else 0))
        clientWrites (streamLog p q d B t (attach v.mem d rs)) ∧
      Folded (window H w m n) p q d w B t (attach v.mem d rs) v.mem b.mem ∧
      readWinner n b.mem = Tiny.pick B t (rs.filterMap id) ∧
      readWinner n b.mem = DenseCoeff.choose B t rs := by
  have eq := replies_attach v.mem d rs
  have len : (attach v.mem d rs).length = rs.length := by
    simpa only [replies, List.length_map] using congrArg List.length eq
  obtain ⟨b, paid, done⟩ := stream_placed h ds (by rw [len]; exact count) addr live code limit
  rw [stream_count, len, eq] at paid
  exact ⟨b, paid, done, by rw [done.pick, eq], by rw [done.choose, eq]⟩

#print axioms updateText
#print axioms updateProgram
#print axioms streamText
#print axioms streamProgram
#print axioms pairText
#print axioms pairProgram
#print axioms update_exact
#print axioms update_contract
#print axioms update_placed
#print axioms update_from_memory
#print axioms update_release
#print axioms update_indirect_safe
#print axioms absent_charge
#print axioms absent_placed
#print axioms First.fold
#print axioms first_best
#print axioms best_pick
#print axioms best_choose
#print axioms loop_exact
#print axioms stream_exact
#print axioms stream_contract
#print axioms chronological
#print axioms stream_placed
#print axioms stream_release
#print axioms pair_exact
#print axioms pair_contract
#print axioms pair_placed
#print axioms orient_run
#print axioms Paid.price
#print axioms Paid.wire_price
#print axioms skip_missing
#print axioms first_hit
#print axioms retain
#print axioms replace
#print axioms no_rows
#print axioms no_columns
#print axioms empty_stream
#print axioms all_missing
#print axioms Test.signed_stream
#print axioms Test.both_absent
#print axioms Test.only_second
#print axioms Test.only_first
#print axioms Test.pair_tie

end CVPRelease.ScoreFold
