import ExactCVP.ReleaseWalkStatePath

/-!
# Width of the changing words

All widths use the magnitude convention of the sparse RAM. The estimate
for a partial sum uses only doubling and the largest possible child. It
continues to hold when every reply disagrees with the requested instance.
-/

namespace CVPRelease.WalkState

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm (bits)

variable {N P h r i : ℕ} {s : State}

/-- Uniform magnitude width for the control words, non-address parameters,
call counter and verification arithmetic. -/
def width (h P : ℕ) : ℕ := h + 10*(P.log2+1) + 5

theorem side_bits (P : ℕ) : P.size ≤ P.log2 + 1 := Nat.size_le.mpr Nat.lt_log2_self

theorem width_log (h P : ℕ) : width h P = h + 10*P.log2 + 15 := by
  unfold width
  omega

theorem small_word {v : ℕ} (hv : v ≤ 28) (h P : ℕ) : v.size ≤ width h P :=
  (Nat.size_le_size hv).trans (show (28 : ℕ).size ≤ width h P from
    (show (28 : ℕ).size ≤ 5 by decide).trans (by unfold width; omega))

theorem height_bits (h : ℕ) : h.size ≤ h := Nat.size_le.mpr Nat.lt_two_pow_self

theorem blocks_lt (P : ℕ) : P^10 < 2^(10*P.size) := by
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_size_self P) (by decide)

theorem rhs_range (hp : 2 ≤ P) (hi : i ≤ 6) :
    0 ≤ rhs P i ∧ rhs P i ≤ 2 * blocks P := by
  have hb := blocks_ge hp
  have hr := rhs_mem P hi
  simp only [targets, List.mem_cons, List.not_mem_nil, or_false] at hr
  omega

theorem rhs_bits (hp : 2 ≤ P) (hi : i ≤ 6) : bits (rhs P i) ≤ 10*P.size+1 := by
  have ⟨lo,hi'⟩ := rhs_range hp hi
  unfold blocks at hi'
  apply Nat.size_le.mpr
  rw [pow_succ]
  have := blocks_lt P
  omega

theorem multiplier_bits (hr : r < P^10 * 2^(h+3)) : r.size ≤ width h P := by
  have small : r < 2^(10*P.size + (h+3)) := by
    rw [pow_add]
    exact hr.trans_le (Nat.mul_le_mul_right _ (blocks_lt P).le)
  exact (Nat.size_le.mpr small).trans (by have := side_bits P; unfold width; omega)

theorem denom_bits (h P : ℕ) : (2^(h+3) : ℕ).size ≤ width h P := by
  rw [Nat.size_pow, width]
  omega

theorem schedule_bits (h : ℕ) : (28*h).size ≤ h+5 := by
  apply Nat.size_le.mpr
  rw [pow_add]
  have : h < 2^h := Nat.lt_two_pow_self
  omega

namespace State

/-- Sharp target estimate at each live level. -/
theorem Valid.target_bound (hs : Valid h s) (hl : s.level < h) :
    s.goal + 3 ≤ 3 * 2^(h - s.level) := by
  have := hs.old
  have := hs.goal
  have := hs.child
  rw [show h-s.level = h-(s.level+1)+1 by omega, pow_succ]
  omega

/-- Includes the one added to a saved sum to distinguish it from empty.
These bounds also cover the degenerate height-zero stop. -/
theorem Valid.sums (hs : Valid h s) :
    s.old.size ≤ h+2 ∧ (s.goal+1).size ≤ h+3 ∧
    bestWord s.best ≤ s.goal+1 ∧ (∀ v, s.candidate = some v → v ≤ s.goal) := by
  have old := hs.old.trans (Nat.mul_le_mul_left 3
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le h (s.level+1))))
  have := hs.goal
  have := hs.child
  refine ⟨Nat.size_le.mpr ?_, Nat.size_le.mpr ?_, ?_, ?_⟩
  · rw [pow_add]
    omega
  · rw [pow_add]
    omega
  · cases e : s.best with
    | none => exact Nat.zero_le _
    | some v => exact Nat.succ_le_succ (hs.best v e).2
  · intro v eq
    unfold candidate at eq
    split at eq
    · exact (hs.best v eq).2
    · contradiction

/-- All data-dependent control fields and the count of unspent positions.
The call descriptor's base addresses remain caller parameters. -/
structure Sizes (h P : ℕ) (s : State) : Prop where
  height : h.size ≤ width h P
  level : s.level.size ≤ width h P
  scale : s.scale.size ≤ width h P
  goal : s.goal.size ≤ width h P
  test : bits (rhs P s.index) ≤ width h P
  old : s.old.size ≤ width h P
  child : s.child.size ≤ width h P
  index : s.index.size ≤ width h P
  seen : bits (Verdict.word s.seen) ≤ width h P
  best : (bestWord s.best).size ≤ width h P
  phase : s.phase.code.size ≤ width h P
  slots : s.slots.size ≤ width h P
  saved : ∀ v, s.best = some v → v.size ≤ width h P
  candidate : ∀ v, s.candidate = some v → v.size ≤ width h P

theorem Valid.sizes (hs : Valid h s) (hp : 2 ≤ P) : Sizes h P s := by
  obtain ⟨old, goal, saved, cand⟩ := hs.sums
  have high : h.size ≤ width h P := (height_bits h).trans (by unfold width; omega)
  have big := goal.trans (show h+3 ≤ width h P by unfold width; omega)
  have target := (Nat.size_le_size (Nat.le_succ s.goal)).trans big
  refine ⟨high, (Nat.size_le_size hs.level).trans high, ?_, target,
    (rhs_bits hp hs.index).trans (by have := side_bits P; unfold width; omega),
    old.trans (by unfold width; omega), small_word (hs.child.trans (by decide)) _ _,
    small_word (hs.index.trans (by decide)) _ _, ?_, (Nat.size_le_size saved).trans big, ?_,
    (Nat.size_le_size hs.slots_le).trans ((schedule_bits h).trans (by unfold width; omega)),
    fun v e => (Nat.size_le_size (hs.best v e).2).trans target,
    fun v e => (Nat.size_le_size (cand v e)).trans target⟩
  · have := hs.level
    rw [hs.scale, Nat.size_pow, width]
    omega
  · cases s.seen
    · exact small_word (v := 0) (by decide) _ _
    · exact small_word (v := 1) (by decide) _ _
  · apply small_word
    cases s.phase <;> decide

theorem follow_sizes (h : ℕ) (hp : 2 ≤ P) (answers : List Bool) :
    Sizes h P ((initial h).follow answers) :=
  ((valid_initial h).follow answers).sizes hp

end State

/-- Both partial and total sums used in checking a candidate stay small, even
when that candidate was obtained entirely from spurious positives. -/
theorem verification_bits {x : Block N} (hx : Fits x h) (p : Coord N) :
    (x.ab p.1 p.2.1 + x.bc p.2.1 p.2.2).size ≤ h+1 ∧
    (value x 0 p).size ≤ h+2 := by
  have a := (hx p.1 p.2.1).1
  have b := (hx p.2.1 p.2.2).2.1
  have c := (hx p.2.2 p.1).2.2
  refine ⟨Nat.size_le.mpr ?_, Nat.size_le.mpr ?_⟩
  · rw [pow_succ]
    omega
  · simp only [value, Nat.shiftRight_zero, pow_add]
    omega

theorem coord_bits (fit : N ≤ P) (h : ℕ) (p : Coord N) :
    p.1.val.size ≤ width h P ∧ p.2.1.val.size ≤ width h P ∧ p.2.2.val.size ≤ width h P := by
  have bound (i : Fin N) : i.val.size ≤ width h P :=
    (Nat.size_le_size (i.isLt.le.trans fit)).trans (by have := side_bits P; unfold width; omega)
  exact ⟨bound _, bound _, bound _⟩

/-- Size of the radix for extracting the three base-N digits. -/
theorem radix_bits (fit : N ≤ P) (h : ℕ) : (N^3).size ≤ width h P := by
  have small : N^3 < 2^(P.size*3) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (fit.trans_lt (Nat.lt_size_self P)) (by decide)
  exact (Nat.size_le.mpr small).trans (by have := side_bits P; unfold width; omega)

#print axioms width
#print axioms State.Valid.sizes
#print axioms State.follow_sizes
#print axioms verification_bits
#print axioms multiplier_bits
#print axioms width_log

end CVPRelease.WalkState
