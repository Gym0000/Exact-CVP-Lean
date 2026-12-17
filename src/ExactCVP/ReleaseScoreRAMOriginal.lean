import ExactCVP.ReleaseTwice
import ExactCVP.ReleaseCleanList
import ExactCVP.ReleaseEdge
import ExactCVP.ReleaseTiny
import ExactCVP.ReleaseScoreRAMSelect

/-! # Cleared original instances and stable selection in the original metric -/

namespace CVPRelease.ScoreRAM

open CVPBase.Distance
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib.Compose (Runs)
open Split (IntTable)
open Edge (Fits FitsTable RowAt)
open CVP.Candidates (best_spec)

variable {m n u : ℕ}

section Original
variable (B : Spec.Basis m n) (t : Fin m → ℚ)

/-- Resident input values for the original instance with its common denominator. -/
def clearedX : IntTable m n := fun i j => clear (denominator B t) (B i j)
def clearedV : Fin m → ℤ := fun i => clear (denominator B t) (t i)

theorem score_key (z : Fin n → ℤ) :
    score (clearedX B t) (clearedV B t) z = key B t z := rfl

theorem score_scaled (z : Fin n → ℤ) :
    (score (clearedX B t) (clearedV B t) z : ℚ) =
      (denominator B t : ℚ)^2 * Tiny.score B t z := by
  rw [score_key, key_eq, Tiny.score_eq]

theorem score_le_iff (z y : Fin n → ℤ) :
    score (clearedX B t) (clearedV B t) z ≤ score (clearedX B t) (clearedV B t) y ↔
      Tiny.score B t z ≤ Tiny.score B t y := by
  rw [score_key, score_key, key_le_iff, Tiny.score_eq, Tiny.score_eq]

theorem score_lt_iff (z y : Fin n → ℤ) :
    score (clearedX B t) (clearedV B t) z < score (clearedX B t) (clearedV B t) y ↔
      Tiny.score B t z < Tiny.score B t y := by
  rw [← not_le, score_le_iff, not_le]

theorem score_eq_iff (z y : Fin n → ℤ) :
    score (clearedX B t) (clearedV B t) z = score (clearedX B t) (clearedV B t) y ↔
      Tiny.score B t z = Tiny.score B t y := by
  rw [le_antisymm_iff, score_le_iff, score_le_iff, le_antisymm_iff]

end Original

variable {W : Window} {s : LinftySVP.Algorithm.Memory} {p q r out w : ℕ}
  {B : Spec.Basis m n} {t : Fin m → ℚ} {Z : IntTable u n} {z : Fin n → ℤ}

theorem original_run (lay : Layout W p q r m n)
    (h : ScoreInput p q r (clearedX B t) (clearedV B t) z s)
    (hx : FitsTable w (clearedX B t)) (hv : Fits w (clearedV B t)) (hz : Fits w z)
    (wide : scoreWidth w m n ≤ (W.env 0).width) :
    Runs W scoreText s (scoreTicks m n) scoreWrites (fun y =>
      Scored p q r w (clearedX B t) (clearedV B t) z y ∧ y 220 = key B t z ∧
      (y 220 : ℚ) = (denominator B t : ℚ)^2 * Tiny.score B t z) := by
  obtain ⟨a, path, result⟩ := score_exact lay h hx hv hz wide
  refine path.runs ⟨result, result.value, ?_⟩
  rw [result.value, score_scaled]

/-- All three comparisons, including equality of distances for distinct rows. -/
structure OriginalScores (out : ℕ) (B : Spec.Basis m n) (t : Fin m → ℚ) (Z : IntTable u n)
    (s : LinftySVP.Algorithm.Memory) : Prop where
  keys : RowAt s out (fun i => key B t (Z i))
  le : ∀ i j : Fin u, s (out+i.val) ≤ s (out+j.val) ↔ Tiny.score B t (Z i) ≤ Tiny.score B t (Z j)
  lt : ∀ i j : Fin u, s (out+i.val) < s (out+j.val) ↔ Tiny.score B t (Z i) < Tiny.score B t (Z j)
  eq : ∀ i j : Fin u, s (out+i.val) = s (out+j.val) ↔ Tiny.score B t (Z i) = Tiny.score B t (Z j)

theorem original_scores (h : RowAt s out (scores (clearedX B t) (clearedV B t) Z)) :
    OriginalScores out B t Z s := by
  refine ⟨h, ?_, ?_, ?_⟩
  · intro i j
    rw [h i, h j]
    exact score_le_iff ..
  · intro i j
    rw [h i, h j]
    exact score_lt_iff ..
  · intro i j
    rw [h i, h j]
    exact score_eq_iff ..

theorem original_table_run (lay : TableLayout W p q r out m n u)
    (h : TableInput p q r out (clearedX B t) (clearedV B t) Z s)
    (hx : FitsTable w (clearedX B t)) (hv : Fits w (clearedV B t)) (hz : FitsTable w Z)
    (wide : scoreWidth w m n ≤ (W.env 0).width) :
    Runs W tableText s (tableTicks u m n) (tableWrites out u) (fun y =>
      Written p q r out w (clearedX B t) (clearedV B t) Z y ∧ OriginalScores out B t Z y) := by
  obtain ⟨_, path, result⟩ := table_exact lay h hx hv hz wide
  exact path.runs ⟨result, original_scores result.values⟩

theorem Best.firstAt {i : Fin u} (h : Best (scores (clearedX B t) (clearedV B t) Z) u i) :
    CVPBase.Selection.FirstAt (squared B t) (List.ofFn Z) i.val := by
  refine ⟨Z i, by simp, ?_⟩
  intro j y hy
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hy
  let a : Fin u := ⟨j,by simpa using hj⟩
  have eq : (List.ofFn Z)[j] = Z a := List.getElem_ofFn hj
  rw [eq]
  have le := (key_le_iff B t (Z i) (Z a)).mp (h.minimal a a.isLt)
  refine ⟨le, fun tie => h.first a a.isLt ?_⟩
  exact le_antisymm (h.minimal a a.isLt) ((key_le_iff B t (Z a) (Z i)).mpr tie.ge)

theorem best_pick {i : Fin u} (h : Best (scores (clearedX B t) (clearedV B t) Z) u i) :
    Tiny.pick B t (List.ofFn Z) = some (Z i) := by
  obtain ⟨y, hy, win⟩ := h.firstAt
  have same : y = Z i := by simpa using hy.symm
  subst y
  cases e : List.ofFn Z with
  | nil => rw [e] at hy; simp at hy
  | cons a xs =>
    rw [e] at hy win
    rw [Tiny.pick_cons]
    obtain ⟨hp, optimal⟩ := best_spec B t a xs
    obtain ⟨le₁, first₁⟩ := win _ _ hp
    obtain ⟨le₂, first₂⟩ := optimal _ _ hy
    have idx := le_antisymm (first₁ (le_antisymm le₁ le₂)) (first₂ (le_antisymm le₂ le₁))
    rw [idx] at hy
    exact hp.symm.trans hy

/-- The actual returned ID minimizes the original rational score with
first-occurrence tie breaking. Reading that coefficient row agrees with Tiny. -/
theorem original_select_run (hu : 0 < u) (lay : TableLayout W p q r out m n u)
    (h : TableInput p q r out (clearedX B t) (clearedV B t) Z s)
    (hx : FitsTable w (clearedX B t)) (hv : Fits w (clearedV B t)) (hz : FitsTable w Z)
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    Runs W selectText s (selectTicks u m n) (selectWrites out u) (fun y =>
      Selected p q r out w (clearedX B t) (clearedV B t) Z y ∧ OriginalScores out B t Z y ∧
      ∃ i : Fin u, y 33 = (i.val : ℤ) ∧ y 220 = key B t (Z i) ∧
        RowAt y (r+i.val*n) (Z i) ∧ Tiny.pick B t (List.ofFn Z) = some (Z i) ∧
        CVPBase.Selection.FirstAt (Tiny.score B t) (List.ofFn Z) i.val) := by
  obtain ⟨_, path, result⟩ := select_exact hu lay h hx hv hz wide
  obtain ⟨i, win, index, value⟩ := result.winner
  refine path.runs ⟨result, original_scores result.values, i, index, value, result.input.zs i,
    best_pick win, ?_⟩
  rw [show Tiny.score B t = squared B t from funext (Tiny.score_eq B t)]
  exact win.firstAt

#print axioms score_key
#print axioms score_le_iff
#print axioms original_run
#print axioms original_table_run
#print axioms original_select_run

end CVPRelease.ScoreRAM
