import ExactCVP.ReleaseWalkState

/-!
# Arithmetic for a single reply

The selectors below are integer words. They allow a single path through
the machine text, including at the two kinds of terminal cursor.
-/

namespace CVPRelease.WalkAdvance

open WalkState CVP.Checks.AVW.HighBits

/-- Two groups of three tests follow the zero test. The quotient is
the multiplier of the block count, including at index zero. -/
theorem test_formula (P : ℕ) {i : ℕ} (hi : i ≤ 6) :
    ((i : ℤ) + 2) / 3 * (blocks P - 3) + i = rhs P i := by
  interval_cases i <;> norm_num [rhs] <;> ring

/-- Addition chain with exponents 2, 4, 5 and 10. -/
theorem tenth_power (P : ℕ) :
    let x := (P : ℤ)
    let y := x*x
    let z := y*y*x
    z*z = blocks P := by
  dsimp only [blocks]
  rw [Nat.cast_pow]
  ring

def last (s : State) : ℤ := if s.index < 6 then 0 else 1

/-- One precisely at the last test of the last child. -/
def closeLevel (s : State) : ℤ := if s.child < 3 then 0 else last s

def hit (s : State) (b : Bool) : ℤ := Verdict.word (s.seen || b)

/-- The tentative best before any reset for a new level. -/
def saved (s : State) (b : Bool) : Option ℕ :=
  if s.index < 6 then s.best else save s.best s.goal (s.seen || b)

def present : Option ℕ → ℤ
  | none => 0
  | some _ => 1

/-- The only event that halves the scale and replaces the old sum. -/
def down (s : State) (b : Bool) : ℤ :=
  closeLevel s * present (saved s b) * (if s.level = 0 then 0 else 1)

def bump (s : State) : ℤ := last s - closeLevel s

/-- Retain the accumulated OR and test position also on a stop. -/
def retain (s : State) (b : Bool) : ℤ := 1 - bump s - down s b

variable {h : ℕ} {s : State}

theorem hit_eq (s : State) (b : Bool) :
    Verdict.word s.seen + Verdict.word b - Verdict.word s.seen * Verdict.word b = hit s b := by
  unfold hit
  cases s.seen <;> cases b <;> rfl

theorem last_eq (v : s.Valid h) : (s.index : ℤ) / 6 = last s := by
  have := v.index
  unfold last
  split <;> omega

theorem close_eq (v : s.Valid h) : last s * ((s.child : ℤ) / 3) = closeLevel s := by
  have := v.child
  unfold closeLevel
  split
  · rw [show (s.child : ℤ) / 3 = 0 by omega, mul_zero]
  · rw [show (s.child : ℤ) / 3 = 1 by omega, mul_one]

theorem zero_test (n : ℕ) : 1 / ((n : ℤ) + 1) = if n = 0 then 1 else 0 := by
  split
  · next e => rw [e]; rfl
  · exact Int.ediv_eq_zero_of_lt (by decide) (by omega)

theorem present_eq (w : Option ℕ) :
    1 - 1 / ((bestWord w : ℤ) + 1) = present w := by
  rw [zero_test]
  cases w <;> simp [bestWord, present]

theorem level_test (s : State) :
    1 - 1 / ((s.level : ℤ) + 1) = if s.level = 0 then 0 else 1 := by
  rw [zero_test]
  split <;> rfl

/-- Adding a new option code is enabled only by the last test, a hit
and the absence of an earlier success. -/
theorem saved_eq (s : State) (b : Bool) :
    (bestWord s.best : ℤ) +
      last s * hit s b * (1 / ((bestWord s.best : ℤ) + 1)) * ((s.goal : ℤ) + 1) =
      (bestWord (saved s b) : ℤ) := by
  rw [zero_test]
  by_cases hi : s.index < 6
  · simp [last, saved, hi]
  · unfold hit saved
    cases s.best <;> cases s.seen || b <;>
      simp [last, hi, save, bestWord, Verdict.word]

/-- The integer register equations to be implemented by the final stores.
The goal is reconstructed from the new old sum and child. -/
structure Update (s : State) (b : Bool) (t : State) : Prop where
  level : (s.level : ℤ) - down s b = (t.level : ℤ)
  scale : (s.scale : ℤ) / (1 + down s b) = (t.scale : ℤ)
  old : (s.old : ℤ) + down s b * ((bestWord (saved s b) : ℤ) - 1 - s.old) = (t.old : ℤ)
  child : ((s.child : ℤ) + bump s) * (1 - down s b) = (t.child : ℤ)
  index : ((s.index : ℤ) + (1 - last s)) * retain s b = (t.index : ℤ)
  seen : hit s b * retain s b = Verdict.word t.seen
  best : (bestWord (saved s b) : ℤ) * (1 - down s b) = (bestWord t.best : ℤ)
  phase : (closeLevel s - down s b) * (1 + present (saved s b)) = (t.phase.code : ℤ)

/-- Agreement with the online walk, including fields that are no longer
used for queries after an abort or a finish. -/
theorem update (live : s.phase = .ask) (b : Bool) : Update s b (s.step b) := by
  rw [State.step, ite_eq_left live]
  by_cases i : s.index < 6
  · have e : closeLevel s = 0 := by simp [closeLevel, last, i]
    rw [ite_eq_left i]
    constructor <;> simp [State.advance, live, Phase.code, retain, bump, down, e, last, i,
      hit, saved]
  rw [ite_eq_right i]
  dsimp only
  by_cases c : s.child < 3
  · rw [ite_eq_left c]
    constructor <;> simp [State.nextChild, live, Phase.code, retain, bump, down, closeLevel,
      c, last, i, saved, Verdict.word]
  rw [ite_eq_right c]
  cases w : save s.best s.goal (s.seen || b) with
  | none =>
    constructor <;> simp [State.close, Phase.code, retain, bump, down, closeLevel,
      c, last, i, saved, w, present, hit]
  | some a =>
    by_cases l : s.level = 0
    · constructor <;> simp [State.close, l, Phase.code, retain, bump, down, closeLevel,
        c, last, i, saved, w, present, hit]
    · have sub : (s.level : ℤ) - 1 = ((s.level - 1 : ℕ) : ℤ) := by omega
      constructor <;> simp [State.close, l, State.start, Phase.code, retain, bump, down,
        closeLevel, c, last, i, saved, w, present, bestWord, Verdict.word, sub,
        Int.natCast_ediv]

#print axioms test_formula
#print axioms tenth_power
#print axioms saved_eq
#print axioms update

end CVPRelease.WalkAdvance
