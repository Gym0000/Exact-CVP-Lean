/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.BatchRational

/-!
# Cost of a contiguous table of candidate vectors

With N candidates, the table occupies cells 30 through 30 + N - 1.
All read-only inputs follow it. The coefficient cursor advances by n
cells for each vector. Its final address can grow like N times n, but
only the bit length of that address contributes to an instruction cost.
-/

@[expose] public section

namespace CVPBase.Selection.Batch

open CVPMachine.Algorithm CVPBase.Distance

/-- Layout without gaps, in order of scores, matrix, target and candidates. -/
def compact (m n N : ℕ) : Rows.Layout :=
  ⟨30 + N, 30 + N + m * n, 30 + N + m * n + m, n⟩

private theorem size_add (a b : ℕ) :
    (a + b).size ≤ a.size + b.size + 1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have ha : a < 2 ^ (a.size + b.size) := Nat.size_le.mp (Nat.le_add_right ..)
  have hb : b < 2 ^ (a.size + b.size) := Nat.size_le.mp (Nat.le_add_left ..)
  omega

private theorem size_mul (a b : ℕ) :
    (a * b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ (Nat.lt_size_self a).le).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self b) (Nat.two_pow_pos _))

/-- The zero-count term is a reference width, independent of the number of
records. Only the bit length of N occurs in the remaining term. -/
def compactWidth (e m n N g v : ℕ) :=
  width e (compact m n 0) m n 30 0 g v + 4 * N.size + (n + 1).size + 4

/-- Four address widths grow with the number of candidates. The final
coefficient address includes the intervening table of N scores as well
as the N vectors of n words each. -/
theorem width_compact_le (e m n N g v : ℕ) :
    width e (compact m n N) m n 30 N g v ≤ compactWidth e m n N g v := by
  have mat : (30 + N + m * n + n).size ≤ (30 + m * n + n).size + N.size + 1 := by
    rw [show 30 + N + m * n + n = 30 + m * n + n + N by omega]
    exact size_add ..
  have target : (30 + N + m * n + m).size ≤ (30 + m * n + m).size + N.size + 1 := by
    rw [show 30 + N + m * n + m = 30 + m * n + m + N by omega]
    exact size_add ..
  have coeff : (30 + N + m * n + m + N * n + n).size ≤
      (30 + m * n + m + n).size + (N.size + (n + 1).size) + 1 := by
    rw [show 30 + N + m * n + m + N * n + n = 30 + m * n + m + n + N * (n + 1)
        by rw [Nat.mul_succ]; omega]
    exact (size_add ..).trans
      (Nat.add_le_add_right (Nat.add_le_add_left (size_mul ..) _) _)
  have table := size_add 30 N
  simp only [compactWidth, compact, width, Rows.width, Row.width, shift, zero_mul, add_zero]
  omega

/-- Uniform charged time budget. The only appearance of N inside a
squared quantity is through its bit length in the operand width. -/
def cost (m n N g v : ℕ) :=
  (N * (m * (9 * n + 16) + 26) + 8) * Row.rate (compactWidth 0 m n N g v) + 1

/-- Transfer the execution bound to an expression with explicit linear
dependence on the table length outside logarithmic factors. -/
theorem cost_le (m n N g v : ℕ) :
    steps m n N * Row.rate (width 0 (compact m n N) m n 30 N g v) + 1 ≤ cost m n N g v := by
  rw [steps_eq]
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Rows.row_rate_mono (width_compact_le 0 m n N g v))) 1

/-- Compact selection with a bound on the actual resident integer widths. -/
theorem compact_select_resident {m n g v : ℕ} (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (x : Fin n → ℤ) (xs : List (Fin n → ℤ)) {mem : Memory}
    (h : Header mem (compact m n (x :: xs).length) m n 30 (x :: xs).length)
    (d : Cleared B t mem (compact m n (x :: xs).length) 30 (x :: xs))
    (matrix : ∀ i j, bits (clear (denominator B t) (B i j)) ≤ g)
    (target : ∀ i, bits (clear (denominator B t) (t i)) ≤ g)
    (coeff : ∀ z ∈ x :: xs, ∀ j, bits (z j) ≤ v) :
    let N := (x :: xs).length
    ∃ r i z, run host (steps m n N + 1) (init mem) = PMF.pure r ∧ r.halted = true ∧
      r.mem 3 = ↑(i : ℕ) ∧ r.mem 2 = key B t z ∧ (x :: xs)[i]? = some z ∧
      FirstAt (squared B t) (x :: xs) i ∧
      ((∀ y, squared B t z ≤ squared B t y) ↔
        ∃ a ∈ x :: xs, ∀ y, squared B t a ≤ squared B t y) ∧
      (∀ a, 30 + N ≤ a → r.mem a = mem a) ∧
      r.time ≤ cost m n N g v ∧
      r.peak ≤ space mem + 2 * r.time := by
  obtain ⟨r, i, z, law, halt, idx, val, found, first, _, _, frame, time, peak⟩ :=
    rational_resident B t h d matrix target coeff
  refine ⟨r, i, z, law, halt, idx, val, found, first, ?_, frame,
    time.trans (cost_le ..), peak⟩
  rw [← first.hit_iff, found]
  simp

/-- The charged log-cost bound and the hit equivalence hold for one run.
The returned record is identified by its original index. The theorem starts
at the resident integer arrays, with no condition on the old score entries. -/
theorem compact_select {m n g v : ℕ} (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (x : Fin n → ℤ) (xs : List (Fin n → ℤ)) {mem : Memory}
    (h : Header mem (compact m n (x :: xs).length) m n 30 (x :: xs).length)
    (d : Cleared B t mem (compact m n (x :: xs).length) 30 (x :: xs))
    (matrix : ∀ i j, (B i j).num.natAbs.size ≤ g)
    (target : ∀ i, (t i).num.natAbs.size ≤ g) (coeff : ∀ z ∈ x :: xs, ∀ j, bits (z j) ≤ v) :
    let N := (x :: xs).length
    ∃ r i z, run host (steps m n N + 1) (init mem) = PMF.pure r ∧ r.halted = true ∧
      r.mem 3 = ↑(i : ℕ) ∧ r.mem 2 = key B t z ∧ (x :: xs)[i]? = some z ∧
      FirstAt (squared B t) (x :: xs) i ∧
      ((∀ y, squared B t z ≤ squared B t y) ↔
        ∃ a ∈ x :: xs, ∀ y, squared B t a ≤ squared B t y) ∧
      (∀ a, 30 + N ≤ a → r.mem a = mem a) ∧
      r.time ≤ cost m n N (g + (denominator B t).size) v ∧
      r.peak ≤ space mem + 2 * r.time :=
  compact_select_resident (g := g + (denominator B t).size) B t x xs h d
    (fun i j => (clear_size ..).trans (Nat.add_le_add_right (matrix i j) _))
    (fun i => (clear_size ..).trans (Nat.add_le_add_right (target i) _)) coeff

end CVPBase.Selection.Batch
