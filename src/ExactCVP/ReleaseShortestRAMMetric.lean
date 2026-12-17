import ExactCVP.ReleaseShortestRAMOrder

/-! The ordering for a single common positive scale, including the missing and
zero cases. IDs are defined before filtering, so rejections still occupy slots. -/

namespace CVPRelease.ShortestRAM

open Spec (Basis Coeff)
open Split (IntTable)
open SVPBoost (Tape Reply)
open CVPBase.Distance (squared)

variable {m n : ℕ} {Q : Basis m n} {X : IntTable m n} {e : ℚ}

/-- No minimality or canonical choice of denominator is needed. -/
structure Cleared (Q : Basis m n) (X : IntTable m n) (e : ℚ) : Prop where
  pos : 0 < e
  entry : ∀ i j, (X i j : ℚ) = e * Q i j

theorem Cleared.scaled (h : Cleared Q X e) (z : Coeff n) :
    (ScoreRAM.score X 0 z : ℚ) = e ^ 2 * squared Q 0 z := by
  unfold ScoreRAM.score ScoreRAM.square ScoreRAM.dot squared
  rw [Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.zero_apply, sub_zero, Int.cast_pow, Int.cast_sum, Int.cast_mul,
    h.entry, mul_assoc, ← Finset.mul_sum, mul_pow]

theorem Cleared.lt (h : Cleared Q X e) (z y : Coeff n) :
    ScoreRAM.score X 0 z < ScoreRAM.score X 0 y ↔ squared Q 0 z < squared Q 0 y := by
  rw [← Int.cast_lt (R := ℚ), h.scaled, h.scaled, mul_lt_mul_iff_right₀ (pow_pos h.pos _)]

theorem Cleared.zero (h : Cleared Q X e) (full : LinearIndependent ℚ Q.col) (z : Coeff n) :
    ScoreRAM.score X 0 z = 0 ↔ z = 0 := by
  rw [← Int.cast_eq_zero (α := ℚ), h.scaled, mul_eq_zero, or_iff_right (pow_pos h.pos 2).ne',
    ← SVPBoost.score_eq, SVPBoost.score, RationalChart.Exact.dot_eq, dotProduct_self_eq_zero,
    Projector.point_eq_latticeMap, map_eq_zero_iff _ (CVPBase.latticeMap_injective_iff.mpr full)]

theorem Cleared.positive (h : Cleared Q X e) (full : LinearIndependent ℚ Q.col) (z : Coeff n) :
    0 < ScoreRAM.score X 0 z ↔ z ≠ 0 := by
  rw [Ne, ← h.zero full z]
  have := ScoreRAM.score_nonneg X 0 z
  omega

theorem Cleared.update (h : Cleared Q X e) (full : LinearIndependent ℚ Q.col)
    (old : Coeff n) (r : Reply n) :
    SVPBoost.update Q Greedy.tie old r =
      if 0 < ScoreRAM.score X 0 (r.getD 0) ∧
         ScoreRAM.score X 0 (r.getD 0) < ScoreRAM.score X 0 old then r.getD 0 else old := by
  simp only [h.positive full, h.lt]
  cases r with
  | none => simp [SVPBoost.update]
  | some z =>
    by_cases nz : z = 0
    · simp [nz, SVPBoost.update_zero]
    · simp [SVPBoost.update, SVPBoost.nonzero_iff, nz, SVPBoost.duel_eq, Greedy.tie]

def entries (xs : Tape n) : Fin (n+xs.length) → Reply n :=
  Fin.append (fun j => some (SVPBoost.unit j)) xs.get

def rows (xs : Tape n) : IntTable (n+xs.length) n := fun i => (entries xs i).getD 0

theorem entries_list (xs : Tape n) : List.ofFn (entries xs) = SVPBoost.columns n ++ xs := by
  rw [List.ofFn_add]
  have left (i : Fin n) : entries xs (Fin.castLE (Nat.le_add_right ..) i) =
      some (SVPBoost.unit i) := Fin.append_left (fun j => some (SVPBoost.unit j)) xs.get i
  simp only [left]
  simp only [entries, Fin.append_right, List.ofFn_get, SVPBoost.columns]

theorem rows_unit (xs : Tape n) (i : Fin n) :
    rows xs (Fin.castAdd xs.length i) = SVPBoost.unit i := by
  rw [rows, entries, Fin.append_left]; rfl

theorem rows_reply (xs : Tape n) (i : Fin xs.length) :
    rows xs (Fin.natAdd n i) = (xs.get i).getD 0 := by
  rw [rows, entries, Fin.append_right]

theorem rows_start (xs : Tape n) (pos : 0 < n) :
    rows xs ⟨0, by omega⟩ = SVPBoost.unit ⟨0,pos⟩ := rows_unit xs ⟨0,pos⟩

/-- The physical ID is uniquely specified even if selected tuples coincide. -/
noncomputable def chosen (X : IntTable m n) (pos : 0 < n) (xs : Tape n) : Fin (n+xs.length) :=
  leader (ScoreRAM.scores X 0 (rows xs)) (by omega) (n+xs.length)

theorem chosen_first (h : Cleared Q X e) (full : LinearIndependent ℚ Q.col)
    (pos : 0 < n) (xs : Tape n) :
    FirstPositive (ScoreRAM.scores X 0 (rows xs)) (n+xs.length) (chosen X pos xs) := by
  apply leader_spec _ _ _ (by omega) le_rfl
  rw [ScoreRAM.scores, h.positive full, rows_start xs pos]
  exact SVPBoost.unit_ne _

theorem fold_rows (h : Cleared Q X e) (full : LinearIndependent ℚ Q.col)
    (xs : Tape n) (ids : List (Fin (n+xs.length))) (i : Fin (n+xs.length)) :
    rows xs (ids.foldl (contest (ScoreRAM.scores X 0 (rows xs))) i) =
      SVPBoost.scan Q Greedy.tie (rows xs i) (ids.map (entries xs)) := by
  induction ids generalizing i with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldl_cons, ih, List.map_cons]
    unfold SVPBoost.scan
    rw [List.foldl_cons, h.update full]
    unfold contest
    by_cases better : 0 < ScoreRAM.score X 0 (rows xs j) ∧
        ScoreRAM.score X 0 (rows xs j) < ScoreRAM.score X 0 (rows xs i)
    all_goals
      simp only [ScoreRAM.scores, rows] at better ⊢
      simp [better]

/-- The comparison fold is the exact original Greedy scan, including its tie policy. -/
theorem chosen_eq (h : Cleared Q X e) (full : LinearIndependent ℚ Q.col)
    (pos : 0 < n) (xs : Tape n) :
    rows xs (chosen X pos xs) = SVPBoost.select Q pos Greedy.tie xs := by
  unfold chosen leader
  rw [List.take_of_length_le (by simp), fold_rows h full, ← List.ofFn_eq_map, entries_list,
    rows_start xs pos]
  simp only [SVPBoost.select, SVPBoost.fallback, SVPBoost.scan, List.foldl_append]

#print axioms Cleared.zero
#print axioms chosen_first
#print axioms chosen_eq

end CVPRelease.ShortestRAM
