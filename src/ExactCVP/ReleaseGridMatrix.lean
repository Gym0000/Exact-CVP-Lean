import ExactCVP.ReleaseGridFinite
import CVP.ListCard

/-!
# Grid data from the rational input matrix

The input is the same rectangular matrix as in the list construction.
The maximum entry size gives a safe common denominator bound and a
column norm bound. Computing the grid does not require coordinates in
the image lattice, a shortest vector, or a Gaussian mass oracle.
-/

namespace CVPRelease.Grid

open CVP.FixedMoves CVP.ListCard CVPBase.Distance

variable {m n g : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)

/-- Maximum of a finite family of naturals, with zero for the empty family. -/
def maxOf (f : Fin m → ℕ) : ℕ := (List.ofFn f).foldr Nat.max 0

/-- Maximum bit length across all absolute numerators and denominators.
The size estimate assigns one bit to a zero numerator. -/
def entryBits : ℕ :=
  maxOf fun i => maxOf fun j =>
    Nat.max ((A i j).num.natAbs.log2 + 1) ((A i j).den.log2 + 1)

/-- Exponent bounding the common denominator from above. -/
def denomBits (m n g : ℕ) : ℕ := 1 + m * (2 + n*g)

/-- The dyadic height derived from the matrix dimensions and entry sizes. -/
def matrixHeight (m n g : ℕ) : ℕ := height n (denomBits m n g) (m+g)

/-- The entire preprocessing grid computed from the rational matrix. -/
def matrixGrid : List Width :=
  grid (seed n (denomBits m n (entryBits A))) n (matrixHeight m n (entryBits A))

theorem matrixGrid_length :
    (matrixGrid A).length = 2*n*(1 + m*(2 + n*entryBits A) + n +
      (2 + n + (m + entryBits A))) + 1 := grid_length ..

theorem le_maxOf (f : Fin m → ℕ) (i : Fin m) : f i ≤ maxOf f := by
  have bound {a : ℕ} {xs : List ℕ} (ha : a ∈ xs) : a ≤ xs.foldr Nat.max 0 := by
    induction xs with
    | nil => simp at ha
    | cons x xs ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp ha with h | h
      · exact h.trans_le (Nat.le_max_left ..)
      · exact (ih h).trans (Nat.le_max_right ..)
  exact bound (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- Simultaneous numerator and denominator bounds for arbitrary matrix entries. -/
theorem entry_bounds (i : Fin m) (j : Fin n) :
    (A i j).num.natAbs.size ≤ entryBits A ∧ (A i j).den.size ≤ entryBits A := by
  let f := fun i j => Nat.max ((A i j).num.natAbs.log2 + 1) ((A i j).den.log2 + 1)
  have h : f i j ≤ entryBits A :=
    (le_maxOf (f i) j).trans (le_maxOf (fun k => maxOf (f k)) i)
  have bits (z : ℕ) : z.size ≤ z.log2 + 1 := Nat.size_le.mpr Nat.lt_log2_self
  exact ⟨(bits _).trans ((Nat.le_max_left ..).trans h),
    (bits _).trans ((Nat.le_max_right ..).trans h)⟩

/-- Bound the grid size by a polynomial in any given entry bit budget. -/
theorem matrixGrid_length_le (hg : ∀ i j, (A i j).num.natAbs < 2^g ∧ (A i j).den < 2^g) :
    (matrixGrid A).length ≤ 2*n*(1 + m*(2 + n*g) + n + (2 + n + (m + g))) + 1 := by
  have max_le {k : ℕ} (f : Fin k → ℕ) (h : ∀ i, f i ≤ g) : maxOf f ≤ g := by
    have bound (xs : List ℕ) (hx : ∀ x ∈ xs, x ≤ g) : xs.foldr Nat.max 0 ≤ g := by
      induction xs with
      | nil => exact Nat.zero_le _
      | cons x xs ih =>
        rw [List.foldr_cons]
        exact max_le (hx x (by simp)) (ih fun y hy => hx y (List.mem_cons_of_mem _ hy))
    apply bound
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact h i
  have hb : entryBits A ≤ g := by
    apply max_le
    intro i
    apply max_le
    intro j
    have hd := (Nat.log2_lt (A i j).den_pos.ne').mpr (hg i j).2
    apply Nat.max_le.mpr
    refine ⟨?_, hd⟩
    by_cases h : (A i j).num.natAbs = 0
    · rw [h, show Nat.log2 0 = 0 by decide]
      omega
    exact (Nat.log2_lt h).mpr (hg i j).1
  rw [matrixGrid_length]
  gcongr

noncomputable section

/-- The bit bound controls the original rational common denominator. -/
theorem denominator_bound :
    denominator A 0 < 2 ^ denomBits m n (entryBits A) := by
  have row (i : Fin m) : (∑ j, (A i j).den.size) ≤ n * entryBits A := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => entryBits A)
      (fun j _ => (entry_bounds A i j).2)
  have rows : (∑ i, (2 + ∑ j, (A i j).den.size)) ≤ m * (2 + n * entryBits A) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => 2 + n * entryBits A)
      (fun i _ => Nat.add_le_add_left (row i) 2)
  have h := denominator_size A 0
  simp only [Pi.zero_apply, Rat.den_zero, Nat.size_one, ← Nat.add_assoc,
    show 1+1 = (2:ℕ) from rfl] at h
  exact Nat.size_le.mp (h.trans (Nat.add_le_add_left rows 1))

/-- The denominator bound supplies a dyadic lower separation for the image lattice. -/
theorem matrix_separated :
    Separated (groupOf A) (1 / 2 ^ denomBits m n (entryBits A)) := by
  intro x hx
  have hp : (0:ℝ) < CVP.NetDepth.separation A := by
    exact_mod_cast CVP.NetDepth.separation_pos A
  have h := (sq_le_sq₀ hp.le (norm_nonneg _)).mp (CVP.NetDepth.gap A x.property hx)
  refine le_trans ?_ h
  rw [CVP.NetDepth.separation, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  exact one_div_le_one_div_of_le (by exact_mod_cast denominator_pos A 0)
    (by exact_mod_cast (denominator_bound A).le)

/-- Linear independence makes the column map a genuine coordinate equivalence.
It is used only in the proof. -/
theorem matrix_coords (hA : LinearIndependent ℚ A.col) :
    ∃ c : groupOf A ≃+ (Fin n → ℤ), ∀ z, (c.symm z : Ambient m) = point A z := by
  let f : (Fin n → ℤ) →+ groupOf A := {
    toFun := fun z => ⟨point A z, ⟨z, rfl⟩⟩
    map_zero' := by
      apply Subtype.ext
      have h := point_sub A 0 0
      rw [sub_zero, sub_self] at h
      exact h
    map_add' := by
      intro x y
      apply Subtype.ext
      change point A (x+y) = point A x + point A y
      rw [← sub_neg_eq_add, point_sub, point_neg, sub_neg_eq_add] }
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      have eq : point A x = point A y := congrArg Subtype.val h
      apply residual_injective A 0 hA
      rw [CVP.FixedMoves.residual, CVP.FixedMoves.residual, eq]
    · intro x
      obtain ⟨z, hz⟩ := x.property
      exact ⟨z, Subtype.ext hz⟩
  exact ⟨(AddEquiv.ofBijective f bij).symm, fun _ => rfl⟩

/-- A rational entry has absolute value at most the magnitude of its numerator. -/
theorem entry_abs_le (i : Fin m) (j : Fin n) : |(A i j : ℝ)| ≤ 2 ^ entryBits A := by
  have hd : (1:ℝ) ≤ (A i j).den := by exact_mod_cast (A i j).den_pos
  rw [Rat.cast_def, abs_div, abs_of_nonneg (zero_le_one.trans hd)]
  refine (div_le_self (abs_nonneg _) hd).trans ?_
  have hn : (A i j).num.natAbs < 2 ^ entryBits A := Nat.size_le.mp (entry_bounds A i j).1
  rw [← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast hn.le

/-- The single-coordinate vector maps to the corresponding input column. -/
theorem point_single (i : Fin m) (j : Fin n) :
    (point A (Pi.single j 1)).ofLp i = (A i j : ℝ) := by
  have eq : (fun k => (((Pi.single j 1 : Fin n → ℤ) k : ℤ) : ℚ)) = (Pi.single j 1 : Fin n → ℚ) := by
    funext k
    by_cases h : k = j
    · simp [h]
    · simp [Pi.single_eq_of_ne h]
  change (A.mulVec (fun k => (((Pi.single j 1 : Fin n → ℤ) k : ℤ) : ℚ)) i : ℝ) = _
  rw [eq, Matrix.mulVec_single_one]
  rfl

/-- Column lengths are bounded using only the row count and entry sizes. -/
theorem column_bound (j : Fin n) :
    ‖point A (Pi.single j 1)‖ ≤ (2:ℝ)^(m + entryBits A) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
  have each (i : Fin m) : ‖(point A (Pi.single j 1)).ofLp i‖^2 ≤
      ((2:ℝ)^entryBits A)^2 := by
    rw [point_single, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (entry_abs_le A i j) 2
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_add, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hm : (m:ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  exact hm.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))

/-- The entire list depends only on the rational input, and works for
every pair of positive budgets that fit its number of independent columns. -/
theorem matrix_grid_ordered (hA : LinearIndependent ℚ A.col) {a b : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (fit : 17*b < n) :
    ContainsPair (groupOf A) (matrixGrid A) a b := by
  obtain ⟨c, hc⟩ := matrix_coords A hA
  apply ordered_dyadic (groupOf A) c (matrix_separated A) _ ha hab fit
  intro j
  rw [hc]
  exact column_bound A j

end
end CVPRelease.Grid
