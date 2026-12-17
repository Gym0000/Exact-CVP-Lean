import ExactCVP.ReleaseMixedRadixRate

/-!
# Rank zero, rank one and small mixed-radix checks

At rank one the enumeration rounds a half tie upwards to build its
three-point window. The stable minimum scan then chooses the lower of the
two tied integers, for both signs and any component outside the column span.
-/

namespace CVPRelease.MixedRadix

open Spec CVPBase CVPBase.Distance
open Tiny (leafCount Table coordQ roundQ)

variable {m : ℕ}

theorem small_guard (c : CVP.Parameters.Schedule) {n : ℕ} (hn : n < 4) :
    Regime.main c n = false := by
  cases h : Regime.main c n with
  | false => rfl
  | true => exact (hn.not_ge (Regime.runs_iff.mp h).rank).elim

theorem zero_rank (A : Basis m 0) (t : Fin m → ℚ) (g : Table m 0)
    (U : Tiny.Change 0) (w : Weights) :
    leafCount 0 = 1 ∧ leaves A t g = [0] ∧ (winner A t g).index = 0 ∧
      best A t g = 0 ∧ solve A t U = 0 ∧ reply A t U = [true] ∧
      Nearest A t (solve A t U) ∧ scanWork w m 0 = w.candidate + m*w.scoreRow := by
  have hi := (first_min A t g).1
  rw [leafCount] at hi
  refine ⟨rfl,?_,by omega,Subsingleton.elim ..,Subsingleton.elim ..,?_,?_,?_⟩
  · change [decode A t g 0] = [0]
    rw [Subsingleton.elim (decode A t g 0) 0]
  · rw [reply_eq, Wire.answer_zero]
  · intro y
    rw [Subsingleton.elim y (solve A t U)]
  · simp [scanWork, candidateWork, rowWork, leafCount]

theorem decode_one (A : Basis m 1) (t : Fin m → ℚ) (g : Table m 1) (a : ℕ) :
    decode A t g a = fun _ => roundQ (coordQ g 0 t) + (a : ℤ) - 1 := by
  funext i
  rw [Subsingleton.elim i 0]
  have h := coordinate A t g (0 : Fin 1) (fun _ => 0) a
  change decode A t g a 0 = _ at h
  rw [h, center_affine]
  simp [Tiny.window, leafCount]

theorem one_rank (A : Basis m 1) (t : Fin m → ℚ) (g : Table m 1) (w : Weights) :
    let b := roundQ (coordQ g 0 t)
    leafCount 1 = 3 ∧
      leaves A t g = [fun _ => b-1, fun _ => b, fun _ => b+1] ∧
      scanWork w m 1 =
        3 * (w.candidate + (w.digit + w.centerCell) + m*(w.scoreRow + w.scoreCell)) +
          2*w.comparison := by
  intro b
  refine ⟨rfl,?_,?_⟩
  · change [decode A t g 0, decode A t g 1, decode A t g 2] = _
    simp only [decode_one, Nat.cast_zero, Nat.cast_one, add_zero, add_sub_cancel_right]
    have he : (2:ℕ) = 1+1 := rfl
    rw [he, Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]
  · rw [scanWork, show leafCount 1 = 3 by rfl]
    simp [candidateWork, digitWork, rowWork]

private theorem compare_one {A : Basis m 1} (ha : LinearIndependent ℚ A.col)
    (t : Fin m → ℚ) (x y : Coeff 1) :
    squared A t x ≤ squared A t y ↔
      ((x 0 : ℚ) - gsCoordinate A 0 t)^2 ≤ ((y 0 : ℚ) - gsCoordinate A 0 t)^2 := by
  have adj : CVP.SmallRank.Adjacent A := by intro i j h; omega
  rw [CVP.SmallRank.represents A t ha adj]
  simp only [Fin.sum_univ_one, CVP.SmallRank.term, CVP.SmallRank.triangular,
    CVP.SmallRank.later, lt_self_iff_false, ite_false, sub_zero]
  exact mul_le_mul_iff_right₀ ((linearIndependent_iff_gsLengthSq_pos A).mp ha 0)

/-- The index is zero precisely on a half tie. Otherwise it is one. -/
theorem one_index {A : Basis m 1} (ha : LinearIndependent ℚ A.col) (t : Fin m → ℚ) :
    let c := gsCoordinate A 0 t
    (winner A t (Tiny.table A)).index = if c = (round c : ℚ) - 1/2 then 0 else 1 := by
  intro c
  let p := winner A t (Tiny.table A)
  obtain ⟨_,hv,_,hm⟩ := first_min A t (Tiny.table A)
  have hdec (a : ℕ) : decode A t (Tiny.table A) a 0 = round c + (a : ℤ) - 1 := by
    rw [decode_one, Tiny.coordQ_eq, Tiny.roundQ_eq]
  have mid (y : Coeff 1) : squared A t (decode A t (Tiny.table A) 1) ≤ squared A t y := by
    rw [compare_one ha, hdec, Nat.cast_one, add_sub_cancel_right]
    change ((round c : ℚ) - c)^2 ≤ ((y 0 : ℚ) - c)^2
    rw [sq_le_sq, abs_sub_comm, abs_sub_comm (y 0 : ℚ)]
    exact round_le c (y 0)
  have hm1 := hm 1 (by decide)
  have hp : p.index ≤ 1 := hm1.2 (le_antisymm hm1.1 (mid _))
  have hm0 := hm 0 (by decide)
  change p.index = _
  split
  · next he =>
    have h0 : squared A t (decode A t (Tiny.table A) 0) ≤
        squared A t (decode A t (Tiny.table A) 1) := by
      rw [compare_one ha, hdec, hdec, Nat.cast_one, Nat.cast_zero, add_zero, add_sub_cancel_right,
        Int.cast_sub, Int.cast_one]
      change ((round c : ℚ) - 1 - c)^2 ≤ ((round c : ℚ) - c)^2
      nlinarith
    exact Nat.eq_zero_of_le_zero (hm0.2 (le_antisymm hm0.1 (h0.trans (mid _))))
  · next he =>
    have hn : p.index ≠ 0 := by
      intro e
      have h := (compare_one ha t _ _).mp hm1.1
      change p.vector = decode A t (Tiny.table A) p.index at hv
      rw [hv, e, hdec, hdec, Nat.cast_zero, Nat.cast_one, add_zero, add_sub_cancel_right,
        Int.cast_sub, Int.cast_one] at h
      change ((round c : ℚ) - 1 - c)^2 ≤ ((round c : ℚ) - c)^2 at h
      exact he (by nlinarith [(round_eq_iff.mp (rfl : round c = round c)).1])
    omega

theorem best_one {A : Basis m 1} (ha : LinearIndependent ℚ A.col) (t : Fin m → ℚ) :
    best A t (Tiny.table A) 0 = -round (-gsCoordinate A 0 t) := by
  let c := gsCoordinate A 0 t
  rw [best, (first_min A t (Tiny.table A)).2.1, one_index ha, decode_one,
    Tiny.coordQ_eq, Tiny.roundQ_eq]
  change round c + (↑(if c = (round c : ℚ)-1/2 then 0 else 1 : ℕ) : ℤ) - 1 = -round (-c)
  obtain ⟨hl,hr⟩ := round_eq_iff.mp (rfl : round c = round c)
  apply neg_injective
  rw [neg_neg, eq_comm, round_eq_iff, Set.mem_Ico]
  split
  · push_cast
    constructor <;> linarith
  · next he =>
    push_cast
    constructor <;> linarith [lt_of_le_of_ne hl (Ne.symm he)]

#print axioms small_guard
#print axioms decode_one
#print axioms compare_one
#print axioms zero_rank
#print axioms one_rank
#print axioms one_index
#print axioms best_one

end CVPRelease.MixedRadix
