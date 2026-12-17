import ExactCVP.ReleaseWalkAdvanceCode

/-!
# Certificates up to the first cursor write

Composition uses the actual successive memories of the named operations.
All estimates refer to the same window, even before the scratch bank has
been initialized.
-/

namespace CVPRelease.WalkAdvance

open WalkState
open LinftySVP.Algorithm (Memory bits bits_add_bound bits_sub_bound bits_mul_bound)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit

variable {h P : ℕ} {s : State} {m : Memory} {b : Bool}

/-- Keep the exact block evaluation for the final clock calculation. -/
structure Checked (h P : ℕ) (os : Ops) (m : Memory) (post : Memory → Prop) : Prop where
  safe : safeBlock (window h P) os m
  targets : writesIn writes os m
  result : post (evalBlock os m)

theorem Checked.append {a c : Ops} {mid post : Memory → Prop}
    (first : Checked h P a m mid)
    (next : ∀ u, mid u → Checked h P c u post) : Checked h P (a ++ c) m post := by
  induction a generalizing m with
  | nil => exact next m first.result
  | cons op os ih =>
    have tail := ih (m := (op.lower bank 0).eval m false)
      ⟨first.safe.2.2, first.targets.2, first.result⟩
    exact ⟨⟨first.safe.1, first.safe.2.1, tail.safe⟩, ⟨first.targets.1, tail.targets⟩,
      tail.result⟩

theorem bits_div (x y : ℤ) : bits (x / y) ≤ bits x :=
  Nat.size_le_size (Int.natAbs_ediv_le_natAbs x y)

theorem word_bits (b : Bool) : bits (Verdict.word b) ≤ 1 := by cases b <;> decide

theorem last_bits (s : State) : bits (last s) ≤ 1 := by unfold last; split <;> decide

theorem close_bits (s : State) : bits (closeLevel s) ≤ 1 := by
  unfold closeLevel
  split
  · decide
  · exact last_bits s

theorem present_bits (w : Option ℕ) : bits (present w) ≤ 1 := by cases w <;> rw [present] <;> decide

theorem down_bits (s : State) (b : Bool) : bits (down s b) ≤ 1 := by
  unfold down
  cases saved s b <;> simp [present]
  · decide
  split
  · decide
  · simpa using close_bits s

theorem bump_bits (s : State) : bits (bump s) ≤ 2 :=
  bits_sub_bound _ _ (last_bits s) (close_bits s)

theorem retain_bits (s : State) (b : Bool) : bits (retain s b) ≤ 4 :=
  bits_sub_bound _ _ (bits_sub_bound 1 _ (by decide) (bump_bits s))
    ((down_bits s b).trans (by decide))

theorem saved_bits (v : s.Valid h) (b : Bool) (P : ℕ) :
    bits (bestWord (saved s b) : ℤ) ≤ width h P := by
  have small : bestWord (saved s b) ≤ s.goal + 1 := by
    unfold saved
    split
    · exact v.sums.2.2.1
    · cases e : save s.best s.goal (s.seen || b) with
      | none => exact Nat.zero_le _
      | some a => exact Nat.succ_le_succ (v.saved _ a e).2
  exact (Nat.size_le_size small).trans (v.sums.2.1.trans (by unfold width; omega))

theorem window_hi (h P : ℕ) : (window h P).hi = 258 := rfl

theorem mark_safe (hp : 2 ≤ P) (v : s.Valid h) (a : s.At h P m)
    (bit : m 229 = Verdict.word b) : safeBlock (window h P) markOps m := by
  have idx : bits (m 247) ≤ width h P := a.bits_le v hp _ (by decide)
  have child : bits (m 246) ≤ width h P := a.bits_le v hp _ (by decide)
  have hs : bits (m 248) ≤ 1 := a.seen.symm ▸ word_bits s.seen
  have hb : bits (m 229) ≤ 1 := bit.symm ▸ word_bits b
  have di := bits_div (m 247) 6
  have dc := bits_div (m 246) 3
  have sum := bits_add_bound _ _ hs hb
  have prod := bits_mul_bound (m 248) (m 229)
  simp [markOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
    operands, memoryAddresses, Finsupp.update_apply, window_hi, operand_width,
    show bits (6:ℤ) = 3 by decide, show bits (3:ℤ) = 2 by decide,
    show bits (1:ℤ) = 1 by decide]
  omega

/-- Until the decision is formed, all resident words are unchanged. -/
def Marked (s : State) (b : Bool) (h P : ℕ) (m : Memory) : Prop :=
  s.At h P m ∧ m 211 = P ∧ m 20 = 1 ∧ m 21 = 3 ∧
  m 23 = last s ∧ m 24 = closeLevel s ∧ m 25 = hit s b

theorem keep_cursor {u : Memory} (a : s.At h P m)
    (same : SameOutside (Finset.Icc 20 34) m u) : s.At h P u := by
  have keep (i : ℕ) (hi : 240 ≤ i) : u i = m i :=
    same _ (by simp only [Finset.mem_Icc]; omega)
  exact ⟨(keep _ (by decide)).trans a.height, (keep _ (by decide)).trans a.level,
    (keep _ (by decide)).trans a.scale, (keep _ (by decide)).trans a.goal,
    (keep _ (by decide)).trans a.test, (keep _ (by decide)).trans a.old,
    (keep _ (by decide)).trans a.child, (keep _ (by decide)).trans a.index,
    (keep _ (by decide)).trans a.seen, (keep _ (by decide)).trans a.best,
    (keep _ (by decide)).trans a.phase⟩

theorem mark_checked (hp : 2 ≤ P) (side : m 211 = P) (v : s.Valid h) (a : s.At h P m)
    (bit : m 229 = Verdict.word b) :
    Checked h P markOps m (Marked s b h P) := by
  refine ⟨mark_safe hp v a bit, ?_, ?_⟩
  · simp [markOps, writesIn, Named.Op.lower, Op.writeAddress, mem_writes]
  refine ⟨keep_cursor a (evalBlock_frame ?_), ?_⟩
  · simp [markOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [markOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, side,
      a.child, a.index, a.seen, bit, last_eq v, close_eq v, hit_eq]

#print axioms mark_checked

end CVPRelease.WalkAdvance
