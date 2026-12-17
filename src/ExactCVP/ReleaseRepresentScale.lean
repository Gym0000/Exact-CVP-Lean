import ExactCVP.ReleaseParityKeys
import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseDistinctRows
import ExactCVP.ReleaseCleanList

/-! # Comparing distances at a common integer scale

Only the order of the scores and their ties matter. The occurrence IDs
remain indices into the original signed rows throughout.
-/

namespace CVPRelease.Represent

open CVPBase.Distance
open Split (IntTable)
open ScoreRAM (score scores)
open ParityKeys (keys)

variable {m n u : ℕ} {X : IntTable m n} {V : Fin m → ℤ} {A : Spec.Basis m n}
  {t : Fin m → ℚ} {e : ℤ}

/-- Pointwise clearing equations, with no minimality or divisibility condition. -/
structure Scaled (A : Spec.Basis m n) (t : Fin m → ℚ) (e : ℤ)
    (X : IntTable m n) (V : Fin m → ℤ) : Prop where
  pos : 0 < e
  matrix : ∀ i j, (X i j : ℚ) = (e : ℚ) * A i j
  target : ∀ i, (V i : ℚ) = (e : ℚ) * t i

theorem canonical (A : Spec.Basis m n) (t : Fin m → ℚ) :
    Scaled A t (denominator A t) (ScoreRAM.clearedX A t) (ScoreRAM.clearedV A t) := by
  refine ⟨by exact_mod_cast denominator_pos A t, fun i j => ?_, fun i => ?_⟩
  · rw [Int.cast_natCast]
    exact clear_eq _ (entry_dvd A t i j)
  · rw [Int.cast_natCast]
    exact clear_eq _ (target_dvd A t i)

theorem Scaled.value (h : Scaled A t e X V) (z : Spec.Coeff n) :
    (score X V z : ℚ) = (e : ℚ)^2 * squared A t z := by
  unfold score ScoreRAM.square ScoreRAM.dot squared
  rw [Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_pow, Int.cast_sub, Int.cast_sum, h.target, ← mul_pow, mul_sub, Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [Int.cast_mul, h.matrix, mul_assoc]

theorem Scaled.le (h : Scaled A t e X V) (z y : Spec.Coeff n) :
    score X V z ≤ score X V y ↔ squared A t z ≤ squared A t y := by
  have := h.pos
  rw [← Int.cast_le (R := ℚ), h.value, h.value, mul_le_mul_iff_right₀ (by positivity)]

theorem Scaled.lt (h : Scaled A t e X V) (z y : Spec.Coeff n) :
    score X V z < score X V y ↔ squared A t z < squared A t y := by
  rw [← not_le, h.le, not_le]

theorem Scaled.tie (h : Scaled A t e X V) (z y : Spec.Coeff n) :
    score X V z = score X V y ↔ squared A t z = squared A t y := by
  rw [le_antisymm_iff, h.le, h.le, le_antisymm_iff]

/-- Extensionality for the stable winner computation, including tie breaking
and the increasing order of last IDs. -/
theorem pairs_congr (key : Fin u → ℕ) {f g : Fin u → ℤ}
    (cmp : ∀ i j, f i ≤ f j ↔ g i ≤ g j) :
    (Winners.pairs key f).map (fun p => (p.1.val, p.2.val)) =
    (Winners.pairs key g).map (fun p => (p.1.val, p.2.val)) := by
  have tie (i j) : f i = f j ↔ g i = g j := by
    rw [le_antisymm_iff, cmp, cmp, le_antisymm_iff]
  have mem (p : Fin u × Fin u) :
      p ∈ Winners.pairs key f ↔ p ∈ Winners.pairs key g := by
    rcases p with ⟨i, j⟩
    simp only [WinnerOrder.mem_iff, cmp, tie]
  apply WinnerClient.eq_of_strict
  · exact List.pairwise_map.mpr ((WinnerOrder.ordered key f).imp fun h => h)
  · exact List.pairwise_map.mpr ((WinnerOrder.ordered key g).imp fun h => h)
  · intro x
    simp only [List.mem_map, mem]

variable (xs : List (Spec.Coeff n))

theorem Scaled.pairs (h : Scaled A t e X V) :
    (Winners.pairs (keys xs) (scores X V xs.get)).map (fun p => (p.1.val, p.2.val)) =
      CleanList.selectIds A t xs := by
  refine (pairs_congr _ ?_).trans (ParityKeys.pairs_eq A t xs)
  exact fun i j => (h.le _ _).trans (WinnerClient.score_le A t xs i j).symm

/-- The stream consumed by the physical gather. -/
noncomputable def ids (X : IntTable m n) (V : Fin m → ℤ) (xs : List (Spec.Coeff n)) :=
  Winners.ids (keys xs) (scores X V xs.get)

theorem ids_le : (ids X V xs).length ≤ xs.length := WinnerRAM.ids_le ..

theorem Scaled.stream (h : Scaled A t e X V) :
    (ids X V xs).map (fun i => (i.val : ℤ)) =
      (CleanList.selectIds A t xs).map (fun p => (p.2 : ℤ)) := by
  rw [← h.pairs xs, ids, Winners.ids, List.map_map, List.map_map]
  rfl

theorem Scaled.gather (h : Scaled A t e X V) :
    (ids X V xs).map xs.get = CleanList.representatives A t xs := by
  rw [CleanList.representatives_eq, ← CleanList.gather_eq, CleanList.gather, ← h.pairs xs,
    ids, Winners.ids, List.map_map, List.map_map]
  exact List.map_congr_left fun p _ => (WinnerClient.readRow_get xs p.2).symm

theorem Scaled.count (h : Scaled A t e X V) :
    (ids X V xs).length = (CleanList.representatives A t xs).length := by
  rw [← h.gather xs, List.length_map]

#print axioms canonical
#print axioms Scaled.value
#print axioms Scaled.le
#print axioms Scaled.lt
#print axioms Scaled.tie
#print axioms pairs_congr
#print axioms Scaled.pairs
#print axioms Scaled.stream
#print axioms Scaled.gather
#print axioms Scaled.count

end CVPRelease.Represent
