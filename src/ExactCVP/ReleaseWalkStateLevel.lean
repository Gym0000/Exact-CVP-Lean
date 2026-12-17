import ExactCVP.ReleaseWalkStatePath

/-!
# Local batch and level equations

These identities describe the cursor fields directly. Each list in a
theorem stands for replies supplied one at a time, independently of the
answers in every other batch.
-/

namespace CVPRelease.WalkState

namespace State

/-- A convenient constructor for displaying intermediate cursor values. -/
def cursor (l scale m d i : ℕ) (seen : Bool) (best : Option ℕ) : State :=
  ⟨l, scale, m, 2*m+d, d, i, seen, best, .ask⟩

variable {l scale m d i : ℕ} {seen : Bool} {best : Option ℕ}
  {bs a b c e : List Bool}

theorem cursor_more (hi : i < 6) (bit : Bool) :
    (cursor l scale m d i seen best).step bit =
      cursor l scale m d (i+1) (seen || bit) best := by
  simp only [step, cursor, hi, ↓reduceIte, advance]

/-- Even a positive prefix leaves the goal and best word unchanged
until the seventh reply. -/
theorem scan_prefix (short : i + bs.length ≤ 6) :
    (cursor l scale m d i seen best).follow bs =
      cursor l scale m d (i + bs.length) (seen || bs.any id) best := by
  induction bs generalizing i seen with
  | nil => simp [follow]
  | cons bit bs ih =>
    rw [List.length_cons] at short
    change ((cursor l scale m d i seen best).step bit).follow bs = _
    rw [cursor_more (by omega), ih (by omega), List.length_cons, List.any_cons, Bool.or_assoc]
    rw [show i+1+bs.length = i+(bs.length+1) by omega]
    rfl

/-- The last child retains its final position on a stop. -/
def endBatch (l scale m d : ℕ) (hit : Bool) (w : Option ℕ) : State :=
  if d < 3 then cursor l scale m (d+1) 0 false w
  else (cursor l scale m d 6 false none).close hit w

theorem cursor_last (l scale m d : ℕ) (seen : Bool) (best : Option ℕ) (bit : Bool) :
    (cursor l scale m d 6 seen best).step bit =
      endBatch l scale m d (seen || bit) (save best (2*m+d) (seen || bit)) := by
  by_cases hd : d < 3
  · simp only [step, cursor, endBatch, hd, Nat.lt_irrefl, ↓reduceIte, nextChild]
    rfl
  · simp only [step, cursor, endBatch, hd, Nat.lt_irrefl, ↓reduceIte]
    cases save best (2*m+d) (seen || bit) <;> rfl

/-- Complete exactly the rest of a scan, including its last reply. -/
theorem scan_end (len : i+bs.length = 7) (idx : i ≤ 6) :
    (cursor l scale m d i seen best).follow bs =
      endBatch l scale m d (seen || bs.any id) (save best (2*m+d) (seen || bs.any id)) := by
  induction bs generalizing i seen with
  | nil => simp at len; omega
  | cons bit bs ih =>
    rw [List.length_cons] at len
    change ((cursor l scale m d i seen best).step bit).follow bs = _
    by_cases hi : i < 6
    · rw [cursor_more hi, ih (by omega) (by omega), List.any_cons, Bool.or_assoc]
      rfl
    · have eq : i = 6 := by omega
      have empty : bs = [] := List.length_eq_zero_iff.mp (by omega)
      subst i bs
      simpa [follow] using cursor_last l scale m d seen best bit

theorem batch (l scale m d : ℕ) (best : Option ℕ) (len : bs.length = 7) :
    (cursor l scale m d 0 false best).follow bs =
      endBatch l scale m d (bs.any id) (save best (2*m+d) (bs.any id)) := by
  simpa only [Bool.false_or] using
    (scan_end (l := l) (scale := scale) (m := m) (d := d) (i := 0)
      (seen := false) (best := best) (bs := bs) (by omega) (by decide))

/-- Four consecutive groups of seven bits implement the original
first-success selector. No restriction is placed on multiple successes. -/
theorem level_follow (l scale m : ℕ) (ha : a.length = 7) (hb : b.length = 7)
    (hc : c.length = 7) (he : e.length = 7) :
    (start l scale m).follow (a ++ b ++ c ++ e) =
      endBatch l scale m 3 (e.any id)
        (Walk.select m (a.any id) (b.any id) (c.any id) (e.any id)) := by
  change (cursor l scale m 0 0 false none).follow _ = _
  rw [follow_append, follow_append, follow_append, batch _ _ _ _ _ ha]
  rw [endBatch, ite_eq_left (by decide : 0 < 3), batch _ _ _ _ _ hb]
  rw [endBatch, ite_eq_left (by decide : 1 < 3), batch _ _ _ _ _ hc]
  rw [endBatch, ite_eq_left (by decide : 2 < 3), batch _ _ _ _ _ he]
  exact congrArg (endBatch l scale m 3 (e.any id)) (save_four m _ _ _ _)

/-- The top and bottom levels use exactly the same failure edge. -/
theorem level_abort (l scale m : ℕ) (ha : a.length = 7) (hb : b.length = 7)
    (hc : c.length = 7) (he : e.length = 7)
    (miss : Walk.select m (a.any id) (b.any id) (c.any id) (e.any id) = none) :
    (start l scale m).follow (a ++ b ++ c ++ e) =
      { cursor l scale m 3 6 (e.any id) none with phase := .abort } := by
  rw [level_follow l scale m ha hb hc he, miss]
  rfl

theorem level_bottom (m : ℕ) (ha : a.length = 7) (hb : b.length = 7)
    (hc : c.length = 7) (he : e.length = 7) {v : ℕ}
    (hit : Walk.select m (a.any id) (b.any id) (c.any id) (e.any id) = some v) :
    (start 0 1 m).follow (a ++ b ++ c ++ e) =
      { cursor 0 1 m 3 6 (e.any id) (some v) with phase := .finish } := by
  rw [level_follow 0 1 m ha hb hc he, hit]
  rfl

theorem level_lower (l m : ℕ) (ha : a.length = 7) (hb : b.length = 7)
    (hc : c.length = 7) (he : e.length = 7) {v : ℕ}
    (hit : Walk.select m (a.any id) (b.any id) (c.any id) (e.any id) = some v) :
    (start (l+1) (2^(l+1)) m).follow (a ++ b ++ c ++ e) = start l (2^l) v := by
  rw [level_follow (l+1) _ m ha hb hc he, hit]
  change start l (2^(l+1) / 2) v = _
  rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]

end State

#print axioms State.cursor
#print axioms State.endBatch
#print axioms State.scan_prefix
#print axioms State.level_follow
#print axioms State.level_abort
#print axioms State.level_bottom
#print axioms State.level_lower

end CVPRelease.WalkState
