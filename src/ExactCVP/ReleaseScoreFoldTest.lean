import ExactCVP.ReleaseScoreFoldTestData

/-! # Executions on the signed fixture, over arbitrary ambient memory -/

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

namespace Test

theorem two {a c : Reply 1} {xs : List (Reply 1)} {s : Memory} {d : ℕ}
    (ds : StreamAt win 3 s d (a :: c :: xs)) : StreamAt win 3 s d [a,c] := by
  have e := ds.finish
  simp only [List.length_cons] at e
  exact ⟨ds.high, by simp only [List.length_cons, List.length_nil]; omega,
    ds.head, ds.tail.head, trivial⟩

/-- There are four calls to the scorer and four skipped descriptors. The
winning address is 261, ahead of both an equal-key different vector and
an exact repeat at a different address. The unscored zero would beat it. -/
theorem signed_stream (s : Memory) :
    Runs win streamText (entry s 266) 258 clientWrites (fun y =>
      y 216 = 1 ∧ y 217 = 261 ∧ y 218 = 9 ∧ y 261 = -5 ∧
      readWinner 1 y = some (vec (-5)) ∧
      readWinner 1 y = DenseCoeff.choose basis target (replies events) ∧
      y 221 = 0 ∧ y 222 = 282 ∧ y 281 = s 281 ∧ y 282 = s 282) := by
  have count : entry s 266 221 = (events.length : ℤ) := by
    simp [entry, Finsupp.update_apply, events]
  obtain ⟨y, path, win, last⟩ :=
    stream_exact (inputs s 266) (slots s 266) count (base s 266) (window_fits ..)
  have choose := (win.chronological (first_best basis target events)).2
  rw [chosen] at win
  obtain ⟨ptr, val⟩ := win.payload first rfl
  have nine : key basis target first.2 = 9 := by norm_num [first, row, key_vec]
  refine path.runs ⟨win.tag, ptr, val.trans nine, (win.valid first rfl).1.data 0,
    win.read, choose, last.count, last.addr, ?_, ?_⟩
  · rw [high_frame path.frame 281 (by decide)]
    simp [entry, descriptors, data, Finsupp.update_apply]
  · rw [high_frame path.frame 282 (by decide)]
    simp [entry, descriptors, data, Finsupp.update_apply]

/-- The two missing pointer words are uninitialized, and are not in the
filtered access log. No score or candidate load occurs. -/
theorem both_absent (s : Memory) :
    Runs win pairText (entry s 266) 27 clientWrites (fun y =>
      y 216 = 0 ∧ readWinner 1 y = none ∧ y 217 = 264 ∧ rowView y 264 1 = 0) ∧
    Observed pairText (entry s 266) (pairLog 258 259 266 basis target none none) ∧
    (pairLog 258 259 266 basis target none none).filterMap id =
      [.read 266 0, .read 268 0] := by
  have ds : StreamAt win 3 (entry s 266) 266 [none,none] := two (slots s 266)
  obtain ⟨y, path, win, loc, miss⟩ := pair_exact (inputs s 266) ds (base s 266)
    (fun _ _ => zeroRow s 266) (window_fits ..)
  have ptr : y 217 = 264 := (miss rfl rfl).trans (by simp [entry, Finsupp.update_apply])
  rw [ptr] at loc
  exact ⟨path.runs ⟨win.tag, win.read, ptr, funext loc.data⟩, path.accesses, rfl⟩

theorem only_second (s : Memory) :
    Runs win pairText (entry s 268) 62 clientWrites (fun y =>
      y 216 = 1 ∧ y 217 = 260 ∧ y 218 = 25 ∧ rowView y 260 1 = vec 3) := by
  have ds : StreamAt win 3 (entry s 268) 268 [none,some far] := two (slots s 268).tail
  obtain ⟨_, path, win, _, _⟩ := pair_exact (inputs s 268) ds (base s 268)
    (fun _ e => nomatch e) (window_fits ..)
  obtain ⟨ptr, val⟩ := win.payload far rfl
  exact path.runs ⟨win.tag, ptr, val.trans (by norm_num [far, row, key_vec]),
    funext (win.valid far rfl).1.data⟩

theorem only_first (s : Memory) :
    Runs win pairText (entry s 270) 62 clientWrites (fun y =>
      y 216 = 1 ∧ y 217 = 260 ∧ y 218 = 25 ∧ rowView y 260 1 = vec 3) := by
  have ds : StreamAt win 3 (entry s 270) 270 [some far,none] := two (slots s 270).tail.tail
  obtain ⟨_, path, win, _, _⟩ := pair_exact (inputs s 270) ds (base s 270)
    (fun e => nomatch e) (window_fits ..)
  obtain ⟨ptr, val⟩ := win.payload far rfl
  exact path.runs ⟨win.tag, ptr, val.trans (by norm_num [far, row, key_vec]),
    funext (win.valid far rfl).1.data⟩

theorem pair_tie (s : Memory) :
    Runs win pairText (entry s 274) 99 clientWrites (fun y =>
      y 216 = 1 ∧ y 217 = 261 ∧ y 218 = 9 ∧ rowView y 261 1 = vec (-5) ∧
      rowView y (y 217).toNat 1 = Orient.combine basis target (some (vec (-5))) (some (vec 1))) := by
  have ds : StreamAt win 3 (entry s 274) 274 [some first, some tied] :=
    two (slots s 274).tail.tail.tail.tail
  obtain ⟨_, path, win, loc, _⟩ := pair_exact (inputs s 274) ds (base s 274)
    (fun e => nomatch e) (window_fits ..)
  rw [advance, tie, ite_eq_right (lt_irrefl _)] at win
  obtain ⟨ptr, val⟩ := win.payload first rfl
  exact path.runs ⟨win.tag, ptr, val.trans (by norm_num [first, row, key_vec]),
    funext (win.valid first rfl).1.data, funext loc.data⟩

#print axioms two
#print axioms zero_better
#print axioms signed_stream
#print axioms both_absent
#print axioms only_second
#print axioms only_first
#print axioms pair_tie

end Test
end CVPRelease.ScoreFold
