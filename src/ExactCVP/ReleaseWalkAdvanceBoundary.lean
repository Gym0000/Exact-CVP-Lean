import ExactCVP.ReleaseWalkAdvancePlaced

/-!
# Boundary runs of the post-vote text

Each example constructs a live machine on top of an arbitrary background
memory. The caller can choose both parts of the surrounding program.
The concrete test, option and phase words are read at the live exit.
-/

namespace CVPRelease.WalkAdvance.Boundary

open WalkState
open LinftySVP.Algorithm
  (Memory Program init init_wellFormed WellFormed run run_one step_const constState)

/-- All data outside the entry ABI are supplied by the caller. -/
structure Entry (h : ℕ) (s : State) (b : Bool) (background : Memory)
    (pc : ℕ) (z : Machine) : Prop where
  start : z.pc = pc
  live : z.halted = false
  well : WellFormed z
  side : z.mem 211 = 2
  vote : z.mem 229 = Verdict.word b
  cursor : s.At h 2 z.mem
  other : ∀ i, i ≠ 211 → i ≠ 229 → (i < 240 ∨ 249 < i) → i ≠ 255 →
    z.mem i = background i

theorem entry_exists (h : ℕ) (s : State) (b : Bool) (m : Memory) (pc : ℕ) :
    ∃ z, Entry h s b m pc z := by
  let a := (m.update 211 2).update 229 (Verdict.word b)
  let c := ((a.update 240 h).update 241 s.level).update 242 s.scale
  let d := ((c.update 243 s.goal).update 244 (rhs 2 s.index)).update 245 s.old
  let e := ((d.update 246 s.child).update 247 s.index).update 248 (Verdict.word s.seen)
  let u := (e.update 249 (bestWord s.best)).update 255 s.phase.code
  let z : Machine := { init u with pc := pc }
  have mem : z.mem = u := rfl
  refine ⟨z, rfl, rfl, init_wellFormed u, ?_, ?_, ?_, ?_⟩
  · simp [mem, u, e, d, c, a, Finsupp.update_apply]
  · simp [mem, u, e, d, c, a, Finsupp.update_apply]
  · constructor <;> simp [mem, u, e, d, c, a, Finsupp.update_apply]
  · intro i _ _ _ _
    simp (disch := omega) only [mem, u, e, d, c, a, Finsupp.update_apply, ite_eq_right]

/-- These cases exhibit actual executions at side two, including the
stored block count and the following instruction of the supplied suffix. -/
def Example (h : ℕ) (s : State) (b : Bool) (t : State) (test best phase : ℤ) : Prop :=
  ∀ (m : Memory) (before after : Program),
    let H := before ++ code ++ after
    ∃ z y, Entry h s b m before.length z ∧ Return H h 2 z y t ∧
      y.mem 34 = 1024 ∧ y.mem 244 = test ∧ y.mem 249 = best ∧ y.mem 255 = phase ∧
      y.pc = before.length + 57 ∧ H[y.pc]? = after[0]?

theorem example_of_step {h : ℕ} {s t : State} {b : Bool} {test best phase : ℤ}
    (v : s.Valid h) (live : s.phase = .ask) (step : s.step b = t)
    (hr : rhs 2 t.index = test) (hb : (bestWord t.best : ℤ) = best)
    (hp : (t.phase.code : ℤ) = phase) : Example h s b t test best phase := by
  intro m before after H
  obtain ⟨z, entry⟩ := entry_exists h s b m before.length
  obtain ⟨y, out, suffix, _⟩ := embedded before after entry.start (P := 2) le_rfl
    entry.side entry.cursor v live entry.vote entry.live
  rw [step] at out
  refine ⟨z, y, entry, out, out.power.trans (by decide), out.cursor.test.trans hr,
    out.cursor.best.trans hb, out.cursor.phase.trans hp, ?_, suffix⟩
  rw [out.next, entry.start, text_size, ticks]

/-- A first hit only changes the OR while the batch is still open. -/
theorem nonfinal_positive :
    Example 2 (State.initial 2) true (State.cursor 1 2 0 0 1 true none) 1022 0 0 :=
  example_of_step (State.valid_initial 2) rfl rfl (by decide) rfl rfl

/-- Test three to four crosses the gap between the two groups of targets. -/
theorem second_group :
    Example 2 (State.cursor 1 2 0 0 3 false none) false
      (State.cursor 1 2 0 0 4 false none) 2046 0 0 := by
  apply example_of_step _ rfl rfl (by decide) rfl rfl
  constructor <;> norm_num [State.cursor]

/-- The previous OR supplies a success even with a negative seventh vote. -/
theorem closing_child :
    Example 2 (State.cursor 1 2 0 0 6 true none) false
      (State.cursor 1 2 0 1 0 false (some 0)) 0 1 0 := by
  apply example_of_step _ rfl rfl rfl rfl rfl
  constructor <;> norm_num [State.cursor]

/-- The last of 28 negatives aborts without lowering the level. -/
theorem all_negative :
    Example 2 ((State.initial 2).follow (List.replicate 27 false)) false
      { State.cursor 1 2 0 3 6 false none with phase := .abort } 2048 0 1 := by
  exact example_of_step ((State.valid_initial 2).follow _) rfl rfl (by decide) rfl rfl

/-- A last hit with goal 21 loses to the earlier 19. The scale falls
from four to two, the new goal is 38 and the option is cleared. -/
theorem early_best :
    Example 5 (State.cursor 2 4 9 3 6 false (some 19)) true
      (State.start 1 2 19) 0 0 0 := by
  apply example_of_step _ rfl rfl rfl rfl rfl
  constructor <;> norm_num [State.cursor]

/-- Only the final vote is positive, so the new sum is the last goal. -/
theorem last_positive :
    Example 2 (State.cursor 1 2 0 3 6 false none) true
      (State.start 0 1 3) 0 0 0 := by
  apply example_of_step _ rfl rfl rfl rfl rfl
  constructor <;> norm_num [State.cursor]

/-- Candidate zero is stored as one, even when the final group misses. -/
theorem finish_zero :
    Example 1 (State.cursor 0 1 0 3 6 false (some 0)) false
      { State.cursor 0 1 0 3 6 false (some 0) with phase := .finish } 2048 1 2 := by
  apply example_of_step _ rfl rfl (by decide) rfl rfl
  constructor <;> norm_num [State.cursor]

/-- At the bottom level a first success on the last call saves the
current goal, sets the final OR and preserves the previous sum. -/
theorem finish_last :
    Example 2 (State.cursor 0 1 1 3 6 false none) true
      { State.cursor 0 1 1 3 6 true (some 5) with phase := .finish } 2048 6 2 := by
  apply example_of_step _ rfl rfl (by decide) rfl rfl
  constructor <;> norm_num [State.cursor]

/-- A continuation that invalidates a zero candidate on the very next
tick. Neither the incoming power register nor the high sentinel is bounded. -/
theorem destructive_suffix (before : Program) (dirty sentinel : ℤ) :
    let H := before ++ code ++ [.const 249 0]
    ∃ z y w : Machine, z.pc = before.length ∧ z.mem 34 = dirty ∧ z.mem 4096 = sentinel ∧
      run H 57 z = PMF.pure y ∧ y.halted = false ∧ y.mem 34 = 1024 ∧
      y.mem 4096 = sentinel ∧ y.mem 249 = 1 ∧ (State.read y.mem).candidate = some 0 ∧
      run H 58 z = PMF.pure w ∧ w.mem 249 = 0 := by
  intro H
  let m : Memory := ((0 : Memory).update 34 dirty).update 4096 sentinel
  obtain ⟨z, y, input, out, power, _, best, _, _, next⟩ :=
    finish_zero m before [.const 249 0]
  have scratch : z.mem 34 = dirty := by
    rw [input.other 34 (by decide) (by decide) (by decide) (by decide)]
    simp [m, Finsupp.update_apply]
  have high : z.mem 4096 = sentinel := by
    rw [input.other 4096 (by decide) (by decide) (by decide) (by decide)]
    simp [m]
  have fetch : H[y.pc]? = some (.const 249 0) := next
  refine ⟨z, y, constState y 249 0, input.start, scratch, high, out.move.path.run_eq,
    out.move.path.live, power, (out.same 4096 (by rw [mem_writes]; omega)).trans high,
    best, ?_, ?_, ?_⟩
  · rw [out.cursor.read]
    rfl
  · change run H (ticks + 1) z = _
    rw [out.resume, run_one, step_const H y 249 0 out.move.path.live fetch]
  · change (y.mem.update 249 0) 249 = 0
    simp

#print axioms entry_exists
#print axioms nonfinal_positive
#print axioms second_group
#print axioms closing_child
#print axioms all_negative
#print axioms early_best
#print axioms last_positive
#print axioms finish_zero
#print axioms finish_last
#print axioms destructive_suffix

end CVPRelease.WalkAdvance.Boundary
