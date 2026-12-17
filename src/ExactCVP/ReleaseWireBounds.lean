import ExactCVP.ReleaseWireLength

/-!
# Reading size bounds from a CVP input

There are two dimension fields and exactly `m * n + m` fractions. Every
fraction costs at least six bits, since its denominator is positive. For
zero rows, only the header records the number of columns.
-/

namespace CVPRelease.Wire

open Spec

variable {m n k : ℕ} (B : Basis m n) (t : Fin m → ℚ)

theorem fractionLength_lower (q : ℚ) : 6 ≤ fractionLength q := by
  have := Nat.size_pos.mpr q.den_pos
  rw [fractionLength_eq]
  omega

private theorem sum_constants (m n c : ℕ) :
    (∑ _ : Fin m, ∑ _ : Fin n, c) + (∑ _ : Fin m, c) = (m * n + m) * c := by
  simp [Nat.add_mul, Nat.mul_assoc]

/-- A lower bound accounting for the header and every positive denominator. -/
theorem cvpBits_length_lower :
    2 * (m.size + n.size) + 4 + (m * n + m) * 6 ≤ (cvpBits B t).length := by
  rw [cvpBits_length, Nat.add_assoc (2 * (m.size + n.size) + 4), ← sum_constants]
  apply Nat.add_le_add_left
  exact Nat.add_le_add
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => fractionLength_lower (B i j))
    (Finset.sum_le_sum fun i _ => fractionLength_lower (t i))

/-- Both binary widths are bounded even if one index type is empty. -/
theorem cvpBits_dimension_sizes :
    m.size ≤ (cvpBits B t).length ∧ n.size ≤ (cvpBits B t).length := by
  have := cvpBits_length_lower B t
  omega

/-- A bound on the column count valid for every rectangle, including zero rows. -/
theorem cvpBits_cols_lt_pow : n < 2 ^ (cvpBits B t).length :=
  Nat.size_le.mp (cvpBits_dimension_sizes B t).2

theorem cvpBits_entry_count : m * n + m ≤ (cvpBits B t).length := by
  have := cvpBits_length_lower B t
  omega

theorem cvpBits_rows_le_length : m ≤ (cvpBits B t).length :=
  (Nat.le_add_left m (m * n)).trans (cvpBits_entry_count B t)

/-- With a row present, its entries bound the column count itself. -/
theorem cvpBits_cols_le_length (hm : 0 < m) : n ≤ (cvpBits B t).length := by
  have hn : n ≤ m * n := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right n hm
  exact hn.trans ((Nat.le_add_right _ _).trans (cvpBits_entry_count B t))

/-- At zero rows, the column count may be large but its full binary header is present. -/
theorem cvpBits_zero_rows_length (A : Basis 0 n) (u : Fin 0 → ℚ) :
    (cvpBits A u).length = 2 * n.size + 4 := by
  simp [cvpBits_length]

/-- Independence in the public solver premise also covers the case of zero rows. -/
theorem cvpBits_dimensions_le_of_independent (h : LinearIndependent ℚ B.col) :
    m ≤ (cvpBits B t).length ∧ n ≤ (cvpBits B t).length := by
  have hn : n ≤ m := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using h.fintype_card_le_finrank
  exact ⟨cvpBits_rows_le_length B t, hn.trans (cvpBits_rows_le_length B t)⟩

private theorem term_le_sum {d : ℕ} (f : Fin d → ℕ) (i : Fin d) :
    f i ≤ ∑ j, f j :=
  Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- The two magnitude widths of any one basis entry fit together in the input. -/
theorem cvpBits_matrix_size (i : Fin m) (j : Fin n) :
    (B i j).num.natAbs.size + (B i j).den.size ≤ (cvpBits B t).length := by
  have entry := term_le_sum (fun l => fractionLength (B i l)) j
  have row := term_le_sum (fun r => ∑ l, fractionLength (B r l)) i
  rw [cvpBits_length]
  rw [fractionLength_eq] at entry
  omega

/-- The target remains part of the input even when the rank is zero. -/
theorem cvpBits_target_size (i : Fin m) :
    (t i).num.natAbs.size + (t i).den.size ≤ (cvpBits B t).length := by
  have entry := term_le_sum (fun r => fractionLength (t r)) i
  rw [cvpBits_length]
  rw [fractionLength_eq] at entry
  omega

/-- Upper bound with independent control of the shape and of each integer width. -/
theorem cvpBits_length_le
    (hB : ∀ i j, (B i j).num.natAbs.size ≤ k ∧ (B i j).den.size ≤ k)
    (ht : ∀ i, (t i).num.natAbs.size ≤ k ∧ (t i).den.size ≤ k) :
    (cvpBits B t).length ≤ 2 * (m.size + n.size) + 4 + (m * n + m) * (4 * k + 4) := by
  have bound (q : ℚ) (hq : q.num.natAbs.size ≤ k ∧ q.den.size ≤ k) :
      fractionLength q ≤ 4 * k + 4 := by
    rw [fractionLength_eq]
    omega
  rw [cvpBits_length, Nat.add_assoc (2 * (m.size + n.size) + 4), ← sum_constants]
  apply Nat.add_le_add_left
  exact Nat.add_le_add
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => bound (B i j) (hB i j))
    (Finset.sum_le_sum fun i _ => bound (t i) (ht i))

/-- Count the dimension pair like one more fraction when all field widths are bounded. -/
theorem cvpBits_length_le_of_widths (hm : m.size ≤ k) (hn : n.size ≤ k)
    (hB : ∀ i j, (B i j).num.natAbs.size ≤ k ∧ (B i j).den.size ≤ k)
    (ht : ∀ i, (t i).num.natAbs.size ≤ k ∧ (t i).den.size ≤ k) :
    (cvpBits B t).length ≤ (m * n + m + 1) * (4 * k + 4) := by
  refine (cvpBits_length_le B t hB ht).trans ?_
  rw [Nat.succ_mul (m * n + m)]
  omega

/-- A uniform size parameter for arbitrary rectangular inputs. It bounds the
number of rationals and the magnitude width of every encoded integer. -/
structure InputBounds (B : Basis m n) (t : Fin m → ℚ) (k : ℕ) : Prop where
  rowBits : m.size ≤ k
  colBits : n.size ≤ k
  entryCount : m * n + m ≤ k
  matrix : ∀ i j, (B i j).num.natAbs.size ≤ k ∧ (B i j).den.size ≤ k
  target : ∀ i, (t i).num.natAbs.size ≤ k ∧ (t i).den.size ≤ k

/-- The actual raw length is always a valid uniform size parameter. -/
theorem cvpBits_bounds : InputBounds B t (cvpBits B t).length where
  rowBits := (cvpBits_dimension_sizes B t).1
  colBits := (cvpBits_dimension_sizes B t).2
  entryCount := cvpBits_entry_count B t
  matrix i j := by have := cvpBits_matrix_size B t i j; omega
  target i := by have := cvpBits_target_size B t i; omega

/-- The converse is quadratic in a common bound on the count and the widths. -/
theorem InputBounds.length_le {B : Basis m n} {t : Fin m → ℚ} (h : InputBounds B t k) :
    (cvpBits B t).length ≤ 4 * (k + 1) ^ 2 := by
  calc
    _ ≤ (m * n + m + 1) * (4 * k + 4) :=
      cvpBits_length_le_of_widths B t h.rowBits h.colBits h.matrix h.target
    _ ≤ (k + 1) * (4 * k + 4) := Nat.mul_le_mul_right _ (Nat.succ_le_succ h.entryCount)
    _ = 4 * (k + 1) ^ 2 := by ring

/-- With a common bound on the two dimensions and each numerator and denominator
width, the number of fractions is quadratic and the bit length is cubic. -/
theorem cvpBits_length_le_cubic (hm : m ≤ k) (hn : n ≤ k)
    (hB : ∀ i j, (B i j).num.natAbs.size ≤ k ∧ (B i j).den.size ≤ k)
    (ht : ∀ i, (t i).num.natAbs.size ≤ k ∧ (t i).den.size ≤ k) :
    (cvpBits B t).length ≤ 4 * (k + 1) ^ 3 := by
  have width {a : ℕ} (ha : a ≤ k) : a.size ≤ k :=
    Nat.size_le.mpr (ha.trans_lt Nat.lt_two_pow_self)
  calc
    _ ≤ (m * n + m + 1) * (4 * k + 4) :=
      cvpBits_length_le_of_widths B t (width hm) (width hn) hB ht
    _ ≤ (k * k + k + 1) * (4 * k + 4) := by gcongr
    _ ≤ 4 * (k + 1) ^ 3 := by ring_nf; omega

end CVPRelease.Wire
