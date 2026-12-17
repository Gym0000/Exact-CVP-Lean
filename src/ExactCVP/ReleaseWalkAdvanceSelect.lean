import ExactCVP.ReleaseWalkAdvanceMarks

/-!
# Committing a batch and selecting the next action

The saved word and all selectors are calculated before overwriting any
cursor word. The saved word still distinguishes no success from target zero.
-/

namespace CVPRelease.WalkAdvance

open WalkState
open LinftySVP.Algorithm (Memory bits bits_add_bound bits_sub_bound bits_mul_bound)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit

variable {h P : ℕ} {s : State} {m : Memory} {b : Bool}

theorem one_bits {z : ℤ} (e : z = 1) : bits z ≤ 1 := by rw [e]; decide

theorem width_min (h P : ℕ) : 15 ≤ width h P := by rw [width_log]; omega

theorem save_safe (hp : 2 ≤ P) (v : s.Valid h) (a : Marked s b h P m) :
    safeBlock (window h P) saveOps m := by
  obtain ⟨cursor, _, one, _, pos, _, hs⟩ := a
  have wo := one_bits one
  have wl : bits (m 23) ≤ 1 := pos.symm ▸ last_bits s
  have wh : bits (m 25) ≤ 1 := hs.symm ▸ word_bits (s.seen || b)
  have wb := cursor.bits_le v hp 249 (by decide)
  have wg := cursor.bits_le v hp 243 (by decide)
  have w1 := wo.trans (show 1 ≤ width h P from (by decide : 1 ≤ 15).trans (width_min h P))
  have incb := bits_add_bound _ _ wb w1
  have incg := bits_add_bound _ _ wg w1
  have div := bits_div (m 20) (m 249 + m 20)
  have p := bits_mul_bound (m 23) (m 25)
  have q := bits_mul_bound (m 23 * m 25) (m 20 / (m 249 + m 20))
  have r := bits_mul_bound (m 23 * m 25 * (m 20 / (m 249 + m 20))) (m 243 + m 20)
  simp [saveOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
    operands, memoryAddresses, Finsupp.update_apply, window_hi, operand_width]
  omega

def SavedAt (s : State) (b : Bool) (h P : ℕ) (m : Memory) : Prop :=
  Marked s b h P m ∧ m 33 = (bestWord (saved s b) : ℤ)

theorem save_checked (hp : 2 ≤ P) (v : s.Valid h) (a : Marked s b h P m) :
    Checked h P saveOps m (SavedAt s b h P) := by
  refine ⟨save_safe hp v a, ?_, ?_⟩
  · simp [saveOps, writesIn, Named.Op.lower, Op.writeAddress, mem_writes]
  obtain ⟨cursor, side, one, three, pos, closed, hs⟩ := a
  refine ⟨⟨keep_cursor cursor (evalBlock_frame ?_), ?_⟩, ?_⟩
  · simp [saveOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [saveOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, side, one,
      three, pos, closed, hs]
  · simp [saveOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, one,
      pos, hs, cursor.best, cursor.goal, saved_eq]

theorem select_safe (hp : 2 ≤ P) (v : s.Valid h) (a : SavedAt s b h P m) :
    safeBlock (window h P) selectOps m := by
  obtain ⟨⟨cursor, _, one, _, pos, closed, _⟩, best⟩ := a
  have wo := one_bits one
  have wl : bits (m 23) ≤ 1 := pos.symm ▸ last_bits s
  have wc : bits (m 24) ≤ 1 := closed.symm ▸ close_bits s
  have wb : bits (m 33) ≤ width h P := best.symm ▸ saved_bits v b P
  have wh := cursor.bits_le v hp 241 (by decide)
  have w1 := wo.trans (show 1 ≤ width h P from (by decide : 1 ≤ 15).trans (width_min h P))
  have incb := bits_add_bound _ _ wb w1
  have inch := bits_add_bound _ _ wh w1
  have db := (bits_div (m 20) (m 33 + m 20)).trans wo
  have dh := (bits_div (m 20) (m 241 + m 20)).trans wo
  have pb := bits_sub_bound _ _ wo db
  have ph := bits_sub_bound _ _ wo dh
  have q := bits_mul_bound (m 24) (m 20 - m 20 / (m 33 + m 20))
  have r := bits_mul_bound (m 24 * (m 20 - m 20 / (m 33 + m 20)))
    (m 20 - m 20 / (m 241 + m 20))
  have d := bits_sub_bound _ _ wl wc
  have e := bits_sub_bound _ _ (wo.trans (Nat.le_succ _)) d
  simp [selectOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
    operands, memoryAddresses, Finsupp.update_apply, window_hi, operand_width]
  omega

def Selected (s : State) (b : Bool) (h P : ℕ) (m : Memory) : Prop :=
  SavedAt s b h P m ∧ m 26 = present (saved s b) ∧ m 28 = down s b ∧
    m 29 = bump s ∧ m 30 = retain s b

theorem select_checked (hp : 2 ≤ P) (v : s.Valid h) (a : SavedAt s b h P m) :
    Checked h P selectOps m (Selected s b h P) := by
  refine ⟨select_safe hp v a, ?_, ?_⟩
  · simp [selectOps, writesIn, Named.Op.lower, Op.writeAddress, mem_writes]
  obtain ⟨⟨cursor, side, one, three, pos, closed, hs⟩, best⟩ := a
  refine ⟨⟨⟨keep_cursor cursor (evalBlock_frame ?_), ?_⟩, ?_⟩, ?_⟩
  · simp [selectOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [selectOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, side, one,
      three, pos, closed, hs]
  · simp [selectOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, best]
  · simp [selectOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, best,
      one, pos, closed, cursor.level, present_eq, level_test, down, bump, retain]

#print axioms save_checked
#print axioms select_checked

end CVPRelease.WalkAdvance
