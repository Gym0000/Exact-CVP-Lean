import ExactCVP.ReleaseMixedRadix
import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseShortestRAM

/-!
# Identifying the first physical row

The two scans use different integer scales. We compare them in the original
rational metric and identify the position before identifying the coefficients.
The table supplied by the enumerator is an arbitrary resident array whose
list of rows is the actual ordered list of leaves.
-/

namespace CVPRelease.TinyChoose

open Spec (Basis Coeff)
open Split (IntTable)
open CVPBase.Distance (squared)
open CVPBase.Selection (FirstAt)
open MixedRadix (leaves winner best)
open Tiny (table leafCount)

variable {m n k : ℕ} {A : Basis m n} {t : Fin m → ℚ}
  {X : IntTable m n} {y : Fin m → ℤ} {Z : IntTable k n} {e : ℤ}

/-- The common scale is a specification parameter. It is never a machine operand. -/
structure Scaled (A : Basis m n) (t : Fin m → ℚ) (X : IntTable m n) (y : Fin m → ℤ)
    (e : ℤ) : Prop where
  pos : 0 < e
  matrix : ∀ i j, (X i j : ℚ) = (e : ℚ) * A i j
  target : ∀ i, (y i : ℚ) = (e : ℚ) * t i

theorem Scaled.score (h : Scaled A t X y e) (z : Coeff n) :
    (ScoreRAM.score X y z : ℚ) = (e : ℚ) ^ 2 * squared A t z := by
  unfold ScoreRAM.score ScoreRAM.square ScoreRAM.dot squared
  rw [Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_pow, Int.cast_sub, Int.cast_sum, h.target, ← mul_pow, mul_sub, Finset.mul_sum]
  simp only [Int.cast_mul, h.matrix, mul_assoc]

theorem Scaled.le (h : Scaled A t X y e) (z v : Coeff n) :
    ScoreRAM.score X y z ≤ ScoreRAM.score X y v ↔ squared A t z ≤ squared A t v := by
  have he : 0 < (e : ℚ) := Int.cast_pos.mpr h.pos
  rw [← Int.cast_le (R := ℚ), h.score, h.score, mul_le_mul_iff_right₀ (pow_pos he _)]

theorem Scaled.lt (h : Scaled A t X y e) (z v : Coeff n) :
    ScoreRAM.score X y z < ScoreRAM.score X y v ↔ squared A t z < squared A t v := by
  rw [← not_le, h.le, not_le]

theorem Scaled.eq (h : Scaled A t X y e) (z v : Coeff n) :
    ScoreRAM.score X y z = ScoreRAM.score X y v ↔ squared A t z = squared A t v := by
  rw [le_antisymm_iff, h.le, h.le, le_antisymm_iff]

/-- Ordered equality requires every occurrence, even on a singular instance. -/
def Ordered (A : Basis m n) (t : Fin m → ℚ) (Z : IntTable k n) : Prop :=
  List.ofFn Z = leaves A t (table A)

theorem Ordered.count (h : Ordered A t Z) : k = leafCount n := by
  have hl := congrArg List.length h
  rw [List.length_ofFn, MixedRadix.length_leaves] at hl
  exact hl

theorem Ordered.positive (h : Ordered A t Z) : 0 < k :=
  h.count.symm ▸ MixedRadix.count_pos n

theorem Ordered.get (h : Ordered A t Z) (i : Fin k) :
    (leaves A t (table A))[i.val]? = some (Z i) := by
  rw [← h]
  simp

theorem Ordered.decode (h : Ordered A t Z) (i : Fin k) :
    Z i = MixedRadix.decode A t (table A) i.val :=
  Option.some.inj ((h.get i).symm.trans
    (MixedRadix.get_leaves _ _ _ _ (i.isLt.trans_eq h.count)))

/-- Indexed form of the handoff for an enumerator writing one code at a time. -/
def rows (A : Basis m n) (t : Fin m → ℚ) : IntTable (leafCount n) n :=
  fun i => MixedRadix.decode A t (table A) i.val

theorem rows_ordered (A : Basis m n) (t : Fin m → ℚ) : Ordered A t (rows A t) := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < leafCount n
  · rw [MixedRadix.get_leaves _ _ _ _ hj, List.getElem?_eq_getElem (by simpa),
      List.getElem_ofFn]
    rfl
  · rw [List.getElem?_eq_none (by simp; omega),
      List.getElem?_eq_none (by rw [MixedRadix.length_leaves]; omega)]

/-- Position used only to describe the return value. -/
def index (A : Basis m n) (t : Fin m → ℚ) := (winner A t (table A)).index

theorem index_lt (A : Basis m n) (t : Fin m → ℚ) : index A t < leafCount n :=
  (MixedRadix.first_min A t (table A)).1

theorem index_get (A : Basis m n) (t : Fin m → ℚ) :
    (leaves A t (table A))[index A t]? = some (best A t (table A)) := by
  rw [MixedRadix.get_leaves _ _ _ _ (index_lt A t)]
  exact congrArg some (MixedRadix.first_min A t (table A)).2.1.symm

theorem index_first (A : Basis m n) (t : Fin m → ℚ) :
    FirstAt (squared A t) (leaves A t (table A)) (index A t) := by
  refine ⟨_, index_get A t, ?_⟩
  intro j z hj
  have hj' := (List.getElem?_eq_some_iff.mp hj).choose
  rw [MixedRadix.length_leaves] at hj'
  rw [MixedRadix.get_leaves _ _ _ _ hj'] at hj
  rw [← Option.some.inj hj]
  exact (MixedRadix.first_min A t (table A)).2.2.2 j hj'

theorem first_of_best {i : Fin k} (scale : Scaled A t X y e)
    (order : Ordered A t Z) (win : ScoreRAM.Best (ScoreRAM.scores X y Z) k i) :
    FirstAt (squared A t) (leaves A t (table A)) i.val := by
  refine ⟨Z i, order.get i, ?_⟩
  intro j z hj
  rw [← order] at hj
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  let a : Fin k := ⟨j, by simpa using lt⟩
  rw [show (List.ofFn Z)[j] = Z a from List.getElem_ofFn lt]
  exact ⟨(scale.le _ _).mp (win.minimal a a.isLt),
    fun tie => win.first a a.isLt ((scale.eq _ _).mpr tie)⟩

/-- Characterize the actual register ID, including the choice among ties. -/
theorem identify {i : Fin k} (scale : Scaled A t X y e) (order : Ordered A t Z)
    (win : ScoreRAM.Best (ScoreRAM.scores X y Z) k i) :
    i.val = index A t ∧ Z i = best A t (table A) := by
  have eq := (first_of_best scale order win).unique (index_first A t)
  have atRow := order.get i
  rw [eq, index_get] at atRow
  exact ⟨eq, (Option.some.inj atRow).symm⟩

/-- In particular, an all-zero score cache selects the first row, even
when that coefficient vector is nonzero. -/
theorem constant_first {f : Fin k → ℤ} {i : Fin k} (win : ScoreRAM.Best f k i)
    (same : ∀ a b, f a = f b) : i.val = 0 := by
  let j : Fin k := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  exact Nat.eq_zero_of_le_zero (win.first j j.isLt (same i j))

#print axioms rows
#print axioms index
#print axioms Scaled.score
#print axioms Scaled.le
#print axioms Scaled.lt
#print axioms Scaled.eq
#print axioms Ordered.count
#print axioms Ordered.positive
#print axioms Ordered.get
#print axioms Ordered.decode
#print axioms rows_ordered
#print axioms index_lt
#print axioms index_get
#print axioms index_first
#print axioms first_of_best
#print axioms identify
#print axioms constant_first

end CVPRelease.TinyChoose
