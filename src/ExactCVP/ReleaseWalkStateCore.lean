import ExactCVP.ReleaseBlockABI
import ExactCVP.ReleaseAdaptive

/-!
# Flat signed-walk control

The immutable parameters are the block descriptor, height and multiplier.
Only the cursor below changes on a reply. Its operations do not construct a
tree, query table, list of answers, or stack of suspended levels.
-/

namespace CVPRelease.WalkState

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum

/-- The two stopped phases distinguish a failed level from a candidate
awaiting verification. Verification can itself reject the candidate. -/
inductive Phase where
  | ask
  | abort
  | finish

instance phaseDecidableEq : DecidableEq Phase := by
  intro p q
  cases p <;> cases q <;> first | exact isTrue rfl | exact isFalse (by intro e; cases e)

/-- Word 255. -/
def Phase.code : Phase → ℕ
  | .ask => 0
  | .abort => 1
  | .finish => 2

/-- The previous completed sum stays fixed throughout all four children.
The best word records only completed batches while a call is pending. -/
structure State where
  level : ℕ
  scale : ℕ
  old : ℕ
  goal : ℕ
  child : ℕ
  index : ℕ
  seen : Bool
  best : Option ℕ
  phase : Phase

/-- Arithmetic form of the seven right hand sides. The index invariant
excludes the default branch. -/
def rhs (P : ℕ) (i : ℕ) : ℤ :=
  let H := blocks P
  match i with
  | 0 => 0
  | 1 => H - 2
  | 2 => H - 1
  | 3 => H
  | 4 => 2*H - 2
  | 5 => 2*H - 1
  | 6 => 2*H
  | _ => 0

/-- A zero word is empty. A successful target of zero has code one. -/
def bestWord : Option ℕ → ℕ
  | none => 0
  | some v => v + 1

/-- Earlier batches have lower targets and take priority. -/
def save (best : Option ℕ) (goal : ℕ) (hit : Bool) : Option ℕ :=
  match best with
  | some v => some v
  | none => if hit then some goal else none

namespace State

/-- Enter a new level with the already computed power of two. -/
def start (l scale m : ℕ) : State :=
  ⟨l, scale, m, 2*m, 0, 0, false, none, .ask⟩

/-- For height zero the empty descent returns the starting sum. -/
def initial : ℕ → State
  | 0 => { start 0 1 0 with best := some 0, phase := .finish }
  | l+1 => start l (Nat.pow 2 l) 0

def advance (s : State) (b : Bool) : State :=
  { s with index := s.index + 1, seen := s.seen || b }

def nextChild (s : State) (w : Option ℕ) : State :=
  { s with goal := s.goal + 1, child := s.child + 1, index := 0, seen := false, best := w }

/-- Commit the last batch. A successful nonfinal level halves the shift
divisor. On a stop we keep the last cursor and the completed OR. -/
def close (s : State) (hit : Bool) : Option ℕ → State
  | none => { s with seen := hit, best := none, phase := .abort }
  | some v =>
    if s.level = 0 then { s with seen := hit, best := some v, phase := .finish }
    else start (s.level - 1) (s.scale / 2) v

/-- Consume exactly one reply at a live cursor. Stopped cursors are
absorbing and request no further replies. -/
def step (s : State) (b : Bool) : State :=
  if s.phase = .ask then
    if s.index < 6 then s.advance b
    else
      let hit := s.seen || b
      let w := save s.best s.goal hit
      if s.child < 3 then s.nextChild w else s.close hit w
  else s

/-- Raw result for the verification stage. Only used at a stop. -/
def candidate (s : State) : Option ℕ :=
  if s.phase = .finish then s.best else none

variable {N P h : ℕ}

/-- The current request uses only the immutable inputs and three varying
fields of the request descriptor. -/
def query (s : State) (hN : 0 < N) (x : Block N) (P h r : ℕ) : Walk.Query P :=
  input hN x P (Nat.pow 2 (h+3)) r s.level s.goal (rhs P s.index)

def output (s : State) (hN : 0 < N) (x : Block N) : Option (Coord N) :=
  verify hN x s.candidate

/-- The shifted sum bound counts completed levels, independently of the
truth of any answer. The extra three make the recurrence homogeneous. -/
structure Valid (h : ℕ) (s : State) : Prop where
  level : s.level ≤ h
  scale : s.scale = 2^s.level
  old : s.old + 3 ≤ 3 * 2^(h - (s.level + 1))
  goal : s.goal = 2*s.old + s.child
  child : s.child ≤ 3
  index : s.index ≤ 6
  best : ∀ v, s.best = some v → 2*s.old ≤ v ∧ v ≤ s.goal
  active : s.phase = .ask → s.level < h
  earlier : s.phase = .ask → ∀ v, s.best = some v → v < s.goal
  fresh : s.phase = .ask → s.index = 0 → s.seen = false
  abort : s.phase = .abort → s.best = none
  finish : s.phase = .finish → s.level = 0 ∧ s.best ≠ none

variable {s : State} {b : Bool} {w : Option ℕ}

theorem valid_start {l scale m : ℕ} (low : l < h) (pow : scale = 2^l)
    (small : m + 3 ≤ 3 * 2^(h - (l+1))) : Valid h (start l scale m) := by
  refine ⟨low.le, pow, small, rfl, Nat.zero_le _, Nat.zero_le _, ?_, fun _ => low, ?_, ?_, ?_, ?_⟩ <;>
    simp [start]

theorem valid_initial (h : ℕ) : Valid h (initial h) := by
  cases h with
  | zero =>
    constructor <;> simp [initial, start]
  | succ l => exact valid_start (Nat.lt_succ_self _) rfl (by simp)

theorem Valid.saved (hs : Valid h s) (hit : Bool) (v : ℕ)
    (eq : save s.best s.goal hit = some v) : 2*s.old ≤ v ∧ v ≤ s.goal := by
  cases e : s.best with
  | some a =>
    rw [e, save] at eq
    exact hs.best v (e.trans eq)
  | none =>
    cases hit with
    | false => simp [e, save] at eq
    | true =>
      have : s.goal = v := by simpa [e, save] using eq
      rw [← this, hs.goal]
      exact ⟨Nat.le_add_right .., le_rfl⟩

theorem Valid.advance (hs : Valid h s) (hi : s.index < 6) (b : Bool) :
    Valid h (s.advance b) :=
  ⟨hs.level, hs.scale, hs.old, hs.goal, hs.child, hi, hs.best, hs.active, hs.earlier,
    fun _ e => False.elim (Nat.succ_ne_zero _ e), hs.abort, hs.finish⟩

theorem Valid.nextChild (hs : Valid h s) (live : s.phase = .ask) (hd : s.child < 3)
    (hw : ∀ v, w = some v → 2*s.old ≤ v ∧ v ≤ s.goal) : Valid h (s.nextChild w) := by
  refine ⟨hs.level, hs.scale, hs.old, congrArg Nat.succ hs.goal, hd, Nat.zero_le _, ?_,
    hs.active, ?_, fun _ _ => rfl, ?_, ?_⟩
  · exact fun v e => ⟨(hw v e).1, Nat.le_succ_of_le (hw v e).2⟩
  · exact fun _ v e => Nat.lt_succ_of_le (hw v e).2
  · simp [State.nextChild, live]
  · simp [State.nextChild, live]

/-- In particular, an arbitrary last child can become the next old sum. -/
theorem Valid.lower (hs : Valid h s) (live : s.phase = .ask) (pos : s.level ≠ 0)
    {v : ℕ} (bound : v ≤ s.goal) :
    Valid h (start (s.level-1) (s.scale/2) v) := by
  have lt := hs.active live
  have eq : s.level - 1 + 1 = s.level := by omega
  refine valid_start (by omega) ?_ ?_
  · rw [hs.scale, ← eq, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2), eq]
  · have old := hs.old
    have goal := hs.goal
    have d := hs.child
    rw [eq, show h - s.level = h - (s.level+1) + 1 by omega, pow_succ]
    omega

theorem Valid.close (hs : Valid h s) (live : s.phase = .ask) (hit : Bool)
    (hw : ∀ v, w = some v → 2*s.old ≤ v ∧ v ≤ s.goal) : Valid h (s.close hit w) := by
  cases w with
  | none =>
    refine ⟨hs.level, hs.scale, hs.old, hs.goal, hs.child, hs.index, hw, ?_, ?_, ?_,
      fun _ => rfl, ?_⟩ <;> simp [State.close]
  | some v =>
    rw [State.close]
    split
    · next e =>
      refine ⟨hs.level, hs.scale, hs.old, hs.goal, hs.child, hs.index, hw, ?_, ?_, ?_,
        ?_, fun _ => ⟨e, by simp⟩⟩ <;> simp
    · next e => exact hs.lower live e (hw v rfl).2

theorem stopped (stop : s.phase ≠ .ask) (b : Bool) : s.step b = s := by
  simp [step, stop]

/-- No promise about the source of the supplied bit is required. -/
theorem Valid.step (hs : Valid h s) (b : Bool) : Valid h (s.step b) := by
  by_cases live : s.phase = .ask
  · rw [State.step, ite_eq_left live]
    by_cases hi : s.index < 6
    · rw [ite_eq_left hi]
      exact hs.advance hi b
    · rw [ite_eq_right hi]
      dsimp only
      split
      · next hd => exact hs.nextChild live hd (hs.saved _)
      · exact hs.close live _ (hs.saved _)
  · rw [stopped live]
    exact hs

end State

#print axioms phaseDecidableEq
#print axioms Phase.code
#print axioms rhs
#print axioms bestWord
#print axioms save
#print axioms State.initial
#print axioms State.step
#print axioms State.query
#print axioms State.output
#print axioms State.valid_initial
#print axioms State.Valid.step

end CVPRelease.WalkState
