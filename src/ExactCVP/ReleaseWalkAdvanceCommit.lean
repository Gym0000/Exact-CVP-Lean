import ExactCVP.ReleaseWalkAdvanceSelect

/-!
# Committing the cursor

Each intermediate assertion lists the live words needed by the rest of
the text. In particular the previous right hand side is dead throughout
this part of the computation.
-/

namespace CVPRelease.WalkAdvance

open WalkState
open LinftySVP.Algorithm (Memory bits bits_add_bound bits_sub_bound bits_mul_bound)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit

variable {h P : ℕ} {s t : State} {m : Memory} {b : Bool}

/-- Only the index, OR and phase of the successor have been stored. -/
def PhaseAt (s : State) (b : Bool) (t : State) (h P : ℕ) (m : Memory) : Prop :=
  m 211 = P ∧ m 240 = h ∧ m 241 = s.level ∧ m 242 = s.scale ∧
  m 245 = s.old ∧ m 246 = s.child ∧ m 247 = t.index ∧ m 248 = Verdict.word t.seen ∧
  m 255 = t.phase.code ∧ m 20 = 1 ∧ m 21 = 3 ∧
  m 28 = down s b ∧ m 29 = bump s ∧ m 33 = bestWord (saved s b)

theorem phase_safe (hp : 2 ≤ P) (v : s.Valid h) (a : Selected s b h P m) :
    safeBlock (window h P) phaseOps m := by
  obtain ⟨⟨⟨cursor, _, one, _, pos, closed, hs⟩, _⟩, someBest, lower, _, keep⟩ := a
  have wo := one_bits one
  have wl : bits (m 23) ≤ 1 := pos.symm ▸ last_bits s
  have wc : bits (m 24) ≤ 1 := closed.symm ▸ close_bits s
  have wh : bits (m 25) ≤ 1 := hs.symm ▸ word_bits (s.seen || b)
  have wp : bits (m 26) ≤ 1 := someBest.symm ▸ present_bits (saved s b)
  have wd : bits (m 28) ≤ 1 := lower.symm ▸ down_bits s b
  have wk : bits (m 30) ≤ 4 := keep.symm ▸ retain_bits s b
  have wi := cursor.bits_le v hp 247 (by decide)
  have stop := bits_sub_bound _ _ wc wd
  have code := bits_add_bound _ _ wo wp
  have inc := bits_sub_bound _ _ wo wl
  have next := bits_add_bound _ _ wi
    (inc.trans ((by decide : 2 ≤ 15).trans (width_min h P)))
  simp [phaseOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
    operands, memoryAddresses, Finsupp.update_apply, window_hi, operand_width]
  omega

theorem phase_checked (hp : 2 ≤ P) (v : s.Valid h) (a : Selected s b h P m)
    (u : Update s b t) : Checked h P phaseOps m (PhaseAt s b t h P) := by
  refine ⟨phase_safe hp v a, ?_, ?_⟩
  · simp [phaseOps, writesIn, Named.Op.lower, Op.writeAddress, mem_writes]
  obtain ⟨⟨⟨cursor, side, one, three, pos, closed, hs⟩, best⟩, someBest, lower, sib, keep⟩ := a
  simp [PhaseAt, phaseOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, side,
    one, three, pos, closed, hs, best, someBest, lower, sib, keep, cursor.height,
    cursor.level, cursor.scale, cursor.old, cursor.child, cursor.index, u.phase, u.index, u.seen]

/-- The scale, level, old sum and option word are now final. -/
def LevelAt (s : State) (b : Bool) (t : State) (h P : ℕ) (m : Memory) : Prop :=
  m 211 = P ∧ m 240 = h ∧ m 241 = t.level ∧ m 242 = t.scale ∧
  m 245 = t.old ∧ m 246 = s.child ∧ m 247 = t.index ∧ m 248 = Verdict.word t.seen ∧
  m 249 = bestWord t.best ∧ m 255 = t.phase.code ∧ m 21 = 3 ∧
  m 29 = bump s ∧ m 31 = 1 - down s b

theorem level_safe (hp : 2 ≤ P) (v : s.Valid h) (a : PhaseAt s b t h P m) :
    safeBlock (window h P) levelOps m := by
  obtain ⟨_, _, level, scale, old, _, _, _, _, one, _, lower, _, best⟩ := a
  have size := v.sizes hp
  have wl : bits (m 241) ≤ width h P := by rw [level]; exact size.level
  have ws : bits (m 242) ≤ width h P := by rw [scale]; exact size.scale
  have wa : bits (m 245) ≤ width h P := by rw [old]; exact size.old
  have wb : bits (m 33) ≤ width h P := best.symm ▸ saved_bits v b P
  have wo := one_bits one
  have wd : bits (m 28) ≤ 1 := lower.symm ▸ down_bits s b
  have denom := bits_add_bound _ _ wo wd
  have mask := bits_sub_bound _ _ wo wd
  have raw := bits_sub_bound _ _ wb (wo.trans ((by decide : 1 ≤ 15).trans (width_min h P)))
  have diff := bits_sub_bound _ _ raw (wa.trans (Nat.le_succ _))
  have prod := bits_mul_bound (m 28) (m 33 - m 20 - m 245)
  simp [levelOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
    operands, memoryAddresses, Finsupp.update_apply, window_hi, operand_width]
  omega

theorem level_checked (hp : 2 ≤ P) (v : s.Valid h) (a : PhaseAt s b t h P m)
    (u : Update s b t) : Checked h P levelOps m (LevelAt s b t h P) := by
  refine ⟨level_safe hp v a, ?_, ?_⟩
  · simp [levelOps, writesIn, Named.Op.lower, Op.writeAddress, mem_writes]
  obtain ⟨side, ht, level, scale, old, child, idx, seen, phase, one, three, lower, sib, best⟩ := a
  simp [LevelAt, levelOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    side, ht, level, scale, old, child, idx, seen, phase, one, three, lower, sib, best,
    u.level, u.scale, u.old, u.best]

/-- All final register equalities except the test, plus the two inputs
to its computation. -/
def GoalAt (t : State) (h P : ℕ) (m : Memory) : Prop :=
  m 211 = P ∧ m 240 = h ∧ m 241 = t.level ∧ m 242 = t.scale ∧ m 243 = t.goal ∧
  m 245 = t.old ∧ m 246 = t.child ∧ m 247 = t.index ∧ m 248 = Verdict.word t.seen ∧
  m 249 = bestWord t.best ∧ m 255 = t.phase.code ∧ m 21 = 3

theorem goal_safe (hp : 2 ≤ P) (v : s.Valid h) (vt : t.Valid h)
    (a : LevelAt s b t h P m) (u : Update s b t) :
    safeBlock (window h P) goalOps m := by
  obtain ⟨_, _, _, _, old, child, _, _, _, _, _, sib, mask⟩ := a
  have wa : bits (m 245) ≤ width h P := by rw [old]; exact (vt.sizes hp).old
  have wc : bits (m 246) ≤ width h P := by rw [child]; exact (v.sizes hp).child
  have wb : bits (m 29) ≤ 2 := sib.symm ▸ bump_bits s
  have wm : bits (m 31) ≤ 2 := by
    rw [mask]
    exact bits_sub_bound 1 _ (by decide) (down_bits s b)
  have sum := bits_add_bound _ _ wc (wb.trans ((by decide : 2 ≤ 15).trans (width_min h P)))
  have prod : bits ((m 246 + m 29) * m 31) ≤ width h P := by
    rw [child, sib, mask, u.child]
    exact (vt.sizes hp).child
  have dbl := bits_add_bound _ _ wa wa
  simp [goalOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
    operands, memoryAddresses, Finsupp.update_apply, window_hi, operand_width]
  omega

theorem goal_checked (hp : 2 ≤ P) (v : s.Valid h) (vt : t.Valid h)
    (a : LevelAt s b t h P m) (u : Update s b t) :
    Checked h P goalOps m (GoalAt t h P) := by
  refine ⟨goal_safe hp v vt a u, ?_, ?_⟩
  · simp [goalOps, writesIn, Named.Op.lower, Op.writeAddress, mem_writes]
  obtain ⟨side, ht, level, scale, old, child, idx, seen, best, phase, three, sib, mask⟩ := a
  have goal : (t.old : ℤ) + t.old + t.child = (t.goal : ℤ) := by have := vt.goal; omega
  simp [GoalAt, goalOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, side,
    ht, level, scale, old, child, idx, seen, best, phase, three, sib, mask, u.child, goal]

#print axioms phase_checked
#print axioms level_checked
#print axioms goal_checked

end CVPRelease.WalkAdvance
