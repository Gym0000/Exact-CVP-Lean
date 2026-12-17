import ExactCVP.ReleaseGramIntegerRun

/-!
# Reading Gram–Schmidt data from a single table

The pivot columns retain all earlier determinants through their diagonal
pairings. They allow recovery of the orthogonal vectors, squared lengths,
and coordinates using just the input and the completed integer table.
-/

namespace CVPRelease.GramInteger

open GramCore CVPBase RationalChart
open scoped Matrix

variable {m n k l : ℕ} {A : Data m n} {t x y : Column m} {s : Table m n}
  {hk : k ≤ n} {i : Fin n}

/-- Undo the scaling by the common denominator, coordinate by coordinate. -/
def unscale (d : ℤ) (y : Column m) : Fin m → ℚ :=
  fun r => Exact.div (Exact.integer (y r)) (Exact.integer d)

/-- Read the determinant at a cut already reached by the table. -/
def scale (A : Data m n) (s : Table m n) : (l : ℕ) → l ≤ n → ℤ
  | 0, _ => 1
  | l + 1, hl => dot (s.cols ⟨l, hl⟩) (A ⟨l, hl⟩)

/-- Recover the unnormalized orthogonal vector at a pivot. -/
def gsVector (A : Data m n) (s : Table m n) (i : Fin n) : Fin m → ℚ :=
  unscale (scale A s i.val i.isLt.le) (s.cols i)

/-- The ratio of adjacent scales gives the squared length. -/
def lengthSq (A : Data m n) (s : Table m n) (i : Fin n) : ℚ :=
  Exact.div (Exact.integer (dot (s.cols i) (A i))) (Exact.integer (scale A s i.val i.isLt.le))

/-- The numerator pairs the stored pivot with the original input `x`. -/
def coordinate (A : Data m n) (s : Table m n) (i : Fin n) (x : Column m) : ℚ :=
  Exact.div (Exact.integer (dot (s.cols i) x)) (Exact.integer (dot (s.cols i) (A i)))

theorem Scaled.unscale_eq (hy : Scaled A hk x y) (hA : LinearIndependent ℚ (basis A).col)
    {d : ℤ} (hd : (d : ℚ) = prefixGramDet (basis A) k hk) :
    unscale d y = projectOff (basis A) k (GramCore.cast x) := by
  funext r
  rw [unscale, Exact.div_eq, Exact.integer_eq, Exact.integer_eq, hy.apply, hd,
    mul_div_cancel_left₀ _ (prefix_pos hA hk).ne']

/-- The pivot formula is available from the instant the cut reaches `i`. -/
theorem Correct.pivot (h : Correct A t hk s) (hi : i.val ≤ k) :
    Scaled A i.isLt.le (A i) (s.cols i) := by
  rcases hi.eq_or_lt with he | hlt
  · subst k
    exact h.cols i le_rfl
  · exact h.frozen i hlt

theorem Correct.scale_eq (h : Correct A t hk s) (hl : l ≤ k) :
    (scale A s l (hl.trans hk) : ℚ) = prefixGramDet (basis A) l (hl.trans hk) := by
  cases l with
  | zero => rw [scale, Int.cast_one, prefixGramDet_zero]
  | succ l =>
    let j : Fin n := ⟨l, hl.trans hk⟩
    exact (h.frozen j hl).diagonal

theorem Correct.scale_current (h : Correct A t hk s) : scale A s k hk = s.denom :=
  Int.cast_injective (α := ℚ) ((h.scale_eq le_rfl).trans h.denom.symm)

theorem Correct.gsVector_eq (h : Correct A t hk s) (hA : LinearIndependent ℚ (basis A).col)
    (hi : i.val ≤ k) : gsVector A s i = rationalGS (basis A) i := by
  rw [gsVector, (h.pivot hi).unscale_eq hA (h.scale_eq hi),
    ProjectionBits.rationalGS_eq_projectOff, basis_col]

theorem Correct.lengthSq_eq (h : Correct A t hk s) (hA : LinearIndependent ℚ (basis A).col)
    (hi : i.val ≤ k) : lengthSq A s i = gsLengthSq (basis A) i := by
  rw [lengthSq, Exact.div_eq, Exact.integer_eq, Exact.integer_eq, (h.pivot hi).diagonal,
    h.scale_eq hi, length_ratio hA]

theorem Correct.coordinate_eq (h : Correct A t hk s) (hA : LinearIndependent ℚ (basis A).col)
    (hi : i.val ≤ k) (x : Column m) :
    coordinate A s i x = gsCoordinate (basis A) i (GramCore.cast x) := by
  rw [coordinate, Exact.div_eq, Exact.integer_eq, Exact.integer_eq]
  exact (h.pivot hi).coordinate hA x

/-- The two scalar quotients directly in the old state, before taking step `i`. -/
theorem run_ratios (hA : LinearIndependent ℚ (basis A).col) (t : Column m) (i : Fin n) :
    let s := run A t i.val
    let v := s.cols i
    let e := dot v (A i)
    (e : ℚ) / (s.denom : ℚ) = gsLengthSq (basis A) i ∧
      (∀ x : Column m, (dot v x : ℚ) / (e : ℚ) =
        gsCoordinate (basis A) i (GramCore.cast x)) ∧
      ∀ j, (dot v (A j) : ℚ) / (e : ℚ) = gsCoeff (basis A) i j := by
  have h := run_correct hA t i.isLt.le
  have hv := h.cols i le_rfl
  refine ⟨?_, hv.coordinate hA, hv.coeff hA⟩
  rw [hv.diagonal, h.denom, length_ratio hA]

/-- The final table suffices to recover even the earlier pivots and all
their coefficients. The final target retains its full orthogonal residual. -/
theorem run_outputs (hA : LinearIndependent ℚ (basis A).col) (t : Column m) :
    let s := run A t n
    (∀ i, gsVector A s i = rationalGS (basis A) i ∧
      lengthSq A s i = gsLengthSq (basis A) i ∧
      coordinate A s i t = gsCoordinate (basis A) i (GramCore.cast t) ∧
      ∀ j, coordinate A s i (A j) = gsCoeff (basis A) i j) ∧
    unscale s.denom s.target = projectOff (basis A) n (GramCore.cast t) := by
  have h := run_correct hA t (le_refl n)
  exact ⟨fun i => ⟨h.gsVector_eq hA i.isLt.le, h.lengthSq_eq hA i.isLt.le,
    h.coordinate_eq hA i.isLt.le t, fun j => h.coordinate_eq hA i.isLt.le (A j)⟩,
    h.target.unscale_eq hA h.denom⟩

end CVPRelease.GramInteger
