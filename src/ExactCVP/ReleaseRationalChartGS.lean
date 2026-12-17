import ExactCVP.ReleaseRationalChartArithmetic
import CVP.SmallRankGS
import CVPBase.Lattice.EuclideanGS

/-!
# Rational Gram–Schmidt and the reverse parameters

Materialize each orthogonalized vector before processing the next column.
The correctness argument uses the triangular recurrence for the library's
rational Gram–Schmidt vectors, which also covers singular inputs.
-/

namespace CVPRelease.RationalChart

open CVPBase
open scoped Matrix

variable {m n d : ℕ}

namespace Exact

private def read : List ℚ → ℕ → ℚ
  | [], _ => zero
  | x :: _, 0 => x
  | _ :: xs, i+1 => read xs i

private theorem read_eq (xs : List ℚ) (i : ℕ) : read xs i = xs[i]?.getD zero := by
  induction xs generalizing i with
  | nil => simp [read]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

/-- Cache a vector so that later dot products reuse its entries. -/
def tabulate (f : Fin n → ℚ) : Fin n → ℚ :=
  let xs := List.ofFn f
  fun i => read xs i.val

theorem tabulate_eq (f : Fin n → ℚ) : tabulate f = f := by
  funext i
  simp only [tabulate, read_eq, List.getElem?_ofFn, dite_eq_left i.isLt]
  rfl

variable (C : Matrix (Fin m) (Fin n) ℚ)

/-- Remove the components of column `j` along strictly earlier table entries. -/
def step (t : Fin n → Fin m → ℚ) (j : Fin n) : Fin m → ℚ :=
  let v := tabulate fun r => C r j
  let a := tabulate fun i : Fin n =>
    if i.val < j.val then div (dot (t i) v) (dot (t i) (t i)) else zero
  tabulate fun r => sub (v r) (sum n fun i => mul (a i) (t i r))

theorem step_eq (t : Fin n → Fin m → ℚ) (j : Fin n)
    (ht : ∀ i : Fin n, i.val < j.val → t i = rationalGS C i) :
    step C t j = rationalGS C j := by
  rw [rationalGS_eq_sub_sum]
  funext r
  have hi : Finset.Iio j = Finset.univ.filter (fun i : Fin n => i.val < j.val) := by
    ext i
    simp
  rw [Pi.sub_apply, Finset.sum_apply, hi, Finset.sum_filter]
  simp only [step, tabulate_eq, sub_eq, sum_eq, mul_eq, div_eq, dot_eq, zero_eq,
    Pi.smul_apply, smul_eq_mul]
  refine congrArg (C r j - ·) (Finset.sum_congr rfl fun i _ => ?_)
  by_cases h : i.val < j.val
  · rw [ite_eq_left h, ite_eq_left h, ht i h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

/-- Entries are stored in column order. No invertibility test is needed. -/
def table : ℕ → Fin n → Fin m → ℚ
  | 0 => fun _ _ => zero
  | k+1 =>
    let t := table k
    if h : k < n then
      let v := step C t ⟨k, h⟩
      fun i => if i.val = k then v else t i
    else t

theorem table_eq (k : ℕ) (i : Fin n) (hi : i.val < k) :
    table C k i = rationalGS C i := by
  induction k generalizing i with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ k ih =>
    rw [table]
    by_cases hk : k < n
    · simp only [dite_eq_left hk]
      by_cases he : i.val = k
      · rw [ite_eq_left he, step_eq C _ _ ih]
        exact congrArg (rationalGS C) (Fin.ext he.symm)
      · rw [ite_eq_right he]
        exact ih i (lt_of_le_of_ne (Nat.le_of_lt_succ hi) he)
    · rw [dite_eq_right hk]
      exact ih i (i.isLt.trans_le (Nat.le_of_not_lt hk))

/-- The requested column needs only the table up to this index. -/
def gs (i : Fin n) : Fin m → ℚ := table C (i.val + 1) i

theorem gs_eq (i : Fin n) : gs C i = rationalGS C i :=
  table_eq C _ i (Nat.lt_succ_self _)

/-- Squared length in the original ambient coordinates. -/
def lengthSq (i : Fin n) : ℚ :=
  let v := gs C i
  dot v v

theorem lengthSq_eq (i : Fin n) : lengthSq C i = gsLengthSq C i := by
  simp only [lengthSq, gs_eq, dot_eq, gsLengthSq]

end Exact

variable (C : Matrix (Fin m) (Fin n) ℚ) (hd : d ≤ n)

/-- The representative minus target, plus just the already drawn coordinates. -/
def residual (target u : Fin m → ℚ) (i : Fin d) (z : Fin d → ℤ) (r : Fin m) : ℚ :=
  Exact.add (Exact.sub (u r) (target r)) (Exact.sum d fun j =>
    if i.val < j.val then Exact.mul (Exact.integer (z j)) (C r (j.castLE hd)) else Exact.zero)

/-- The conditional center reads a rational representative and an integer history. -/
def center (target u : Fin m → ℚ) (i : Fin d) (z : Fin d → ℤ) : ℚ :=
  let g := Exact.gs C (i.castLE hd)
  Exact.div (Exact.neg (Exact.dot g (residual C hd target u i z))) (Exact.dot g g)

/-- The scalar sampler consumes this squared width directly. -/
def widthSq (Q : ℚ) (i : Fin d) : ℚ := Exact.div Q (Exact.lengthSq C (i.castLE hd))

theorem residual_eq (target u : Fin m → ℚ) (i : Fin d) (z : Fin d → ℤ) :
    residual C hd target u i z =
      u - target + ∑ j ∈ Finset.Ioi i, z j • C.col (j.castLE hd) := by
  have hi : Finset.Ioi i = Finset.univ.filter (fun j : Fin d => i.val < j.val) := by
    ext j
    simp
  funext r
  rw [Pi.add_apply, Finset.sum_apply, hi, Finset.sum_filter]
  simp only [residual, Exact.add_eq, Exact.sub_eq, Exact.sum_eq, Exact.mul_eq,
    Exact.integer_eq, Exact.zero_eq, Pi.sub_apply,
    Pi.smul_apply, zsmul_eq_mul, Matrix.col_apply]

theorem center_eq (target u : Fin m → ℚ) (i : Fin d) (z : Fin d → ℤ) :
    center C hd target u i z =
      -(rationalGS C (i.castLE hd) ⬝ᵥ
        (u - target + ∑ j ∈ Finset.Ioi i, z j • C.col (j.castLE hd))) /
        gsLengthSq C (i.castLE hd) := by
  simp only [center, Exact.div_eq, Exact.neg_eq, Exact.dot_eq, Exact.gs_eq,
    residual_eq, gsLengthSq]

theorem widthSq_eq (Q : ℚ) (i : Fin d) :
    widthSq C hd Q i = Q / gsLengthSq C (i.castLE hd) := by
  rw [widthSq, Exact.div_eq, Exact.lengthSq_eq]

/-- Values before and at the current position have no effect on this draw. -/
theorem center_congr (target u : Fin m → ℚ) (i : Fin d) {z w : Fin d → ℤ}
    (h : ∀ j, i < j → z j = w j) :
    center C hd target u i z = center C hd target u i w := by
  have hsum : (∑ j ∈ Finset.Ioi i, z j • C.col (j.castLE hd)) =
      ∑ j ∈ Finset.Ioi i, w j • C.col (j.castLE hd) :=
    Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_Ioi.mp hj)]
  rw [center_eq, center_eq, hsum]

theorem widthSq_pos_of_ne {Q : ℚ} (hQ : 0 < Q) (i : Fin d)
    (hi : rationalGS C (i.castLE hd) ≠ 0) : 0 < widthSq C hd Q i := by
  rw [widthSq_eq]
  exact div_pos hQ (lt_of_le_of_ne (gsLengthSq_nonneg C _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp hi)))

theorem widthSq_pos (hC : LinearIndependent ℚ C.col) {Q : ℚ} (hQ : 0 < Q) (i : Fin d) :
    0 < widthSq C hd Q i := by
  rw [widthSq_eq]
  exact div_pos hQ ((linearIndependent_iff_gsLengthSq_pos C).mp hC _)

#print axioms Exact.read
#print axioms Exact.tabulate
#print axioms Exact.step
#print axioms Exact.table
#print axioms Exact.gs
#print axioms Exact.lengthSq
#print axioms residual
#print axioms center
#print axioms widthSq
#print axioms Exact.read_eq
#print axioms Exact.tabulate_eq
#print axioms Exact.step_eq
#print axioms Exact.table_eq
#print axioms Exact.gs_eq
#print axioms Exact.lengthSq_eq
#print axioms residual_eq
#print axioms center_eq
#print axioms center_congr
#print axioms widthSq_eq
#print axioms widthSq_pos_of_ne
#print axioms widthSq_pos

end CVPRelease.RationalChart
