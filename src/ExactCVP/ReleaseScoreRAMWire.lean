import ExactCVP.ReleaseScoreRAMOriginal
import ExactCVP.ReleaseScoreRAMCost

/-! # Widths from the original CVP encoding and a list-facing entry -/

namespace CVPRelease.ScoreRAM

open CVPBase.Distance
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt)
open Spec (Basis Coeff cvpBits)

variable {m n k H L p q r out : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {s : LinftySVP.Algorithm.Memory} {z : Coeff n} {xs : List (Coeff n)}

/-- Maximum of the coefficient allowance and twice the original input
length. This includes the common denominator and all original numerators. -/
def wireWidth (B : Basis m n) (t : Fin m → ℚ) (k : ℕ) :=
  max (2*(cvpBits B t).length) k

theorem cleared_bits (B : Basis m n) (t : Fin m → ℚ) (k : ℕ) :
    FitsTable (wireWidth B t k) (clearedX B t) ∧ Fits (wireWidth B t k) (clearedV B t) := by
  have hd := Twice.denominator_bits B t
  have bounds := Wire.cvpBits_bounds B t
  unfold wireWidth
  constructor
  · intro i j
    exact (clear_size (denominator B t) (B i j)).trans (by have := (bounds.matrix i j).1; omega)
  · intro i
    exact (clear_size (denominator B t) (t i)).trans (by have := (bounds.target i).1; omega)

theorem wire_word_bound (B : Basis m n) (t : Fin m → ℚ) (k H L : ℕ) :
    wordBound H L (wireWidth B t k) m n ≤
      11*(cvpBits B t).length + 4*k + (max H L).size + 5 := by
  obtain ⟨_, _⟩ := Wire.cvpBits_dimension_sizes B t
  unfold wordBound wireWidth
  omega

theorem wire_run (lay : Layout (window H (wireWidth B t k) m n) p q r m n)
    (h : ScoreInput p q r (clearedX B t) (clearedV B t) z s) (hz : Fits k z) :
    Runs (window H (wireWidth B t k) m n) scoreText s (scoreTicks m n) scoreWrites (fun y =>
      y 220 = key B t z ∧ (y 220 : ℚ) = (denominator B t : ℚ)^2 * Tiny.score B t z) := by
  obtain ⟨hx, hv⟩ := cleared_bits B t k
  have fit : Fits (wireWidth B t k) z := fun i => (hz i).trans (le_max_right ..)
  obtain ⟨_, path, result⟩ := score_exact lay h hx hv fit (Nat.le_of_succ_le (window_fits ..))
  refine path.runs ⟨result.value, ?_⟩
  rw [result.value, score_scaled]

theorem list_words (h : RowAt s out (scores (clearedX B t) (clearedV B t) xs.get)) :
    WordsAt s out (xs.map (key B t)) := by
  have vals : RowAt s out (fun i => key B t (xs.get i)) := h
  have eq : List.ofFn (fun i => key B t (xs.get i)) = xs.map (key B t) := by
    rw [← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  rw [← eq]
  exact Edge.rowAt_iff_words.mp vals

theorem list_fit (B : Basis m n) (t : Fin m → ℚ) (hz : ∀ z ∈ xs, Fits k z) :
    FitsTable (wireWidth B t k) xs.get :=
  fun i j => (hz (xs.get i) (List.get_mem ..) j).trans (le_max_right ..)

/-- The score words are in exact list order, including for the empty list. -/
theorem list_run (lay : TableLayout (window H (wireWidth B t k) m n) p q r out m n xs.length)
    (h : TableInput p q r out (clearedX B t) (clearedV B t) xs.get s)
    (hz : ∀ z ∈ xs, Fits k z) :
    Runs (window H (wireWidth B t k) m n) tableText s (tableTicks xs.length m n)
      (tableWrites out xs.length) (fun y =>
        WordsAt y out (xs.map (key B t)) ∧ Cursor r out n 0 xs.length y ∧
        TableInput p q r out (clearedX B t) (clearedV B t) xs.get y) := by
  obtain ⟨hx, hv⟩ := cleared_bits B t k
  obtain ⟨_, path, result⟩ := table_exact lay h hx hv (list_fit B t hz)
    (Nat.le_of_succ_le (window_fits ..))
  exact path.runs ⟨list_words result.values, result.endpoints, result.input⟩

/-- Selection from a nonempty coefficient list, with no supplied distance
array. The score words are still available at the same positions. -/
theorem list_select_run (hne : xs ≠ [])
    (lay : TableLayout (window H (wireWidth B t k) m n) p q r out m n xs.length)
    (h : TableInput p q r out (clearedX B t) (clearedV B t) xs.get s)
    (hz : ∀ z ∈ xs, Fits k z) :
    Runs (window H (wireWidth B t k) m n) selectText s (selectTicks xs.length m n)
      (selectWrites out xs.length) (fun y =>
        WordsAt y out (xs.map (key B t)) ∧ Cursor r out n 0 xs.length y ∧
        ∃ i : Fin xs.length, y 33 = (i.val : ℤ) ∧ y 220 = key B t (xs.get i) ∧
          RowAt y (r+i.val*n) (xs.get i) ∧ Tiny.pick B t xs = some (xs.get i) ∧
          CVPBase.Selection.FirstAt (Tiny.score B t) xs i.val) := by
  obtain ⟨hx, hv⟩ := cleared_bits B t k
  obtain ⟨_, path, result⟩ := select_exact (List.length_pos_iff.mpr hne) lay h hx hv
    (list_fit B t hz) (window_fits ..)
  obtain ⟨i, win, idx, val⟩ := result.winner
  refine path.runs ⟨list_words result.values, result.endpoints, i, idx, val,
    result.input.zs i, ?_, ?_⟩
  · simpa only [List.ofFn_get] using best_pick win
  · rw [show Tiny.score B t = squared B t from funext (Tiny.score_eq B t)]
    simpa only [List.ofFn_get] using win.firstAt

#print axioms wire_word_bound
#print axioms wire_run
#print axioms list_run
#print axioms list_select_run

end CVPRelease.ScoreRAM
