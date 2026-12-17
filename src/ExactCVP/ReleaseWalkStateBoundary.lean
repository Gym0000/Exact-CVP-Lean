import ExactCVP.ReleaseWalkStateLevel
import ExactCVP.ReleaseWalkStateResult

/-!
# Boundary cases for the flat controller

The constant-reply and late-positive families have arbitrary heights.
The small examples also exercise the concrete word reader and the
orientation of the three encoded tables.
-/

namespace CVPRelease.WalkState

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum

namespace State

private theorem groups (b : Bool) :
    List.replicate 28 b =
      List.replicate 7 b ++ List.replicate 7 b ++ List.replicate 7 b ++ List.replicate 7 b :=
  rfl

/-- Twenty-eight positive replies per completed level still choose zero.
This also displays the correct power of two at every lower endpoint. -/
theorem true_prefix (l n : ℕ) :
    (initial (l+1+n)).follow (List.replicate (28*n) true) = start l (2^l) 0 := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, List.replicate_add, follow_append,
      show l+1+(n+1) = (l+1)+1+n by omega, ih, groups]
    exact level_lower l 0 rfl rfl rfl rfl rfl

/-- This is a candidate of zero, even when the subsequent check fails. -/
theorem all_true (h : ℕ) :
    let s := (initial h).follow (List.replicate (28*h) true)
    s.phase = .finish ∧ s.candidate = some 0 := by
  cases h with
  | zero => exact ⟨rfl, rfl⟩
  | succ n =>
    have eq : (initial (n+1)).follow (List.replicate (28*(n+1)) true) =
        { cursor 0 1 0 3 6 true (some 0) with phase := .finish } := by
      rw [Nat.mul_succ, List.replicate_add, follow_append, show n+1 = 0+1+n by omega,
        true_prefix, groups]
      exact level_bottom 0 rfl rfl rfl rfl rfl
    dsimp only
    rw [eq]
    exact ⟨rfl, rfl⟩

/-- Abort is possible at every level. The special case n = 0 uses only
negative replies, and l = 0 aborts at the very bottom. -/
theorem abort_at (l n : ℕ) :
    (initial (l+1+n)).follow
      (List.replicate (28*n) true ++ List.replicate 28 false) =
        { cursor l (2^l) 0 3 6 false none with phase := .abort } := by
  rw [follow_append, true_prefix, groups]
  exact level_abort l (2^l) 0 rfl rfl rfl rfl rfl

theorem all_false (l : ℕ) (more : List Bool) :
    (initial (l+1)).follow (List.replicate 28 false ++ more) =
      { cursor l (2^l) 0 3 6 false none with phase := .abort } := by
  rw [follow_append]
  have eq : (initial (l+1)).follow (List.replicate 28 false) = _ := abort_at l 0
  rw [eq]
  exact follow_stopped (by simp) more

end State

namespace Boundary

/-- Only the very last reply at each level is positive. -/
def late : ℕ → List Bool
  | 0 => []
  | n+1 => late n ++ (List.replicate 27 false ++ [true])

theorem late_length (n : ℕ) : (late n).length = 28*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [late, ih, Nat.mul_succ]

private theorem split_late :
    List.replicate 27 false ++ [true] = List.replicate 7 false ++ List.replicate 7 false ++
      List.replicate 7 false ++ (List.replicate 6 false ++ [true]) := rfl

private theorem last_choice (m : ℕ) :
    Walk.select m false false false true = some (2*m+3) := rfl

private theorem twice (n : ℕ) : 2*(3*(2^n-1))+3 = 3*(2^(n+1)-1) := by
  rw [pow_succ]
  have := Nat.two_pow_pos n
  omega

/-- This sequence attains the worst doubling recurrence, with deliberately
unconstrained replies to repeated or inconsistent tests. -/
theorem maximal_prefix (l n : ℕ) :
    (State.initial (l+1+n)).follow (late n) = State.start l (2^l) (3*(2^n-1)) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [late, State.follow_append, show l+1+(n+1) = (l+1)+1+n by omega, ih, split_late,
      ← twice]
    exact State.level_lower l _ rfl rfl rfl rfl (last_choice _)

theorem maximal_candidate (n : ℕ) :
    ((State.initial (n+1)).follow (late (n+1))).candidate = some (3*(2^(n+1)-1)) := by
  have eq : (State.initial (n+1)).follow (late (n+1)) =
      { State.cursor 0 1 (3*(2^n-1)) 3 6 true (some (3*(2^(n+1)-1))) with
        phase := .finish } := by
    rw [late, State.follow_append, show n+1 = 0+1+n by omega, maximal_prefix, split_late]
    rw [show 0+1+n = n+1 by omega, ← twice]
    exact State.level_bottom _ rfl rfl rfl rfl (last_choice _)
  rw [eq]
  rfl

/-- The padded side two has these seven numerical right hand sides.
In particular the register does not store the ordinal as the test. -/
theorem side_two :
    (List.range 7).map (rhs 2) = [0, 1022, 1023, 1024, 2046, 2047, 2048] := by decide

/-- At six replies the first positive is still in the OR. At seven it
has moved into the best word, with a distinct nonempty code for zero. -/
theorem first_batch :
    let s := (State.initial 2).follow [true,false,false,false,false,false]
    s.index = 6 ∧ s.seen = true ∧ s.best = none ∧
      s.step false = State.cursor 1 2 0 1 0 false (some 0) ∧ bestWord (s.step false).best = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Two positives compete in the middle of the level. The earlier one
wins, even with a false seventh reply in its batch. -/
theorem middle_priority :
    (State.start 2 4 9).follow (List.replicate 7 false ++
        (true :: List.replicate 6 false) ++ List.replicate 7 true ++ List.replicate 7 false) =
      State.start 1 2 19 :=
  State.level_lower 1 9 rfl rfl rfl rfl rfl

/-- A final call with no previous success. Outside the descriptor and
reply, every word can contain irrelevant data. -/
def lastCall (b : Bool) (i : ℕ) : ℤ :=
  if i = 229 then Verdict.word b else
  if i = 240 then 2 else if i = 241 then 0 else if i = 242 then 1 else
  if i = 243 then 5 else if i = 244 then 2048 else if i = 245 then 1 else
  if i = 246 then 3 else if i = 247 then 6 else if i = 248 then 0 else
  if i = 249 then 0 else if i = 255 then 0 else -19

theorem register_boundary :
    State.read (lastCall false) = State.cursor 0 1 1 3 6 false none ∧
    (dispatch (lastCall false)).phase = .abort ∧
    (dispatch (lastCall true)).phase = .finish ∧
    (dispatch (lastCall true)).candidate = some 5 := ⟨rfl,rfl,rfl,rfl⟩

/-- N = 2, base = 300, point (1,1,0), label 6. The three cells are
303, 306 and 309. The mismatching value 6 decodes to the same point
as the accepted value 14. Word 249 holds the successor code 15. -/
def exampleWords (i : ℕ) : ℤ :=
  if i = 210 then 2 else if i = 212 then 300 else
  if i = 249 then 15 else if i = 255 then 2 else
  if i = 303 then 4 else if i = 306 then 2 else if i = 309 then 8 else -7

theorem verify_boundary :
    selected exampleWords = ⟨true,1,1,0⟩ ∧
    checkWords exampleWords 2 300 (some 6) = .empty ∧
    checkWords exampleWords 2 300 none = .empty := ⟨rfl,rfl,rfl⟩

/-- A genuine signed singleton with negative edges. A false choice of
three passes through the finish phase but fails the weight check. -/
def singleton : Block 1 := encode (fun _ _ => -9) (fun _ _ => 17) (fun _ _ => -2)

theorem singleton_boundary :
    height singleton = 1 ∧
    ((State.initial 1).follow (List.replicate 28 true)).output (by decide) singleton =
      some (0,0,0) ∧
    ((State.initial 1).follow (late 1)).output (by decide) singleton = none ∧
    ((State.initial 1).follow (List.replicate 28 false)).output (by decide) singleton = none := by
  have win := (State.all_true 1).2
  have bad := maximal_candidate 0
  have miss := State.all_false 0 []
  rw [List.append_nil] at miss
  rw [State.output, win, State.output, bad, miss]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Boundary

#print axioms State.all_true
#print axioms State.all_false
#print axioms State.abort_at
#print axioms Boundary.late
#print axioms Boundary.maximal_candidate
#print axioms Boundary.side_two
#print axioms Boundary.first_batch
#print axioms Boundary.middle_priority
#print axioms Boundary.register_boundary
#print axioms Boundary.verify_boundary
#print axioms Boundary.singleton
#print axioms Boundary.singleton_boundary

end CVPRelease.WalkState
