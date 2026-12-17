/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.BatchGrowth
public import CVPBase.Selection.BatchSpace
public import CVPBase.Selection.BatchLayout
import Mathlib.Tactic.Ring

/-!
# Execution bounds with the initial image included

The input is a compact placement of preprocessed integers. For fixed
dimensions and width parameters, the singleton case supplies the constants
in the bounds for any nonempty list. A placement exists for every instance.
The setup that converts an encoded rational problem to this representation
is a separate algorithm.
-/

@[expose] public section

namespace CVPBase.Selection.Batch
open CVPMachine.Algorithm CVPBase.Distance

/-- The complete image, including its fixed prefix, fits in N copies of
the footprint of a singleton batch. -/
theorem extent_le (m n N : ℕ) (hN : 1 ≤ N) : extent m n N ≤ extent m n 1 * N := by
  have h := Nat.le_mul_of_pos_right (30 + m * n + m) hN
  unfold extent
  calc
    _ = (30 + m * n + m) + (N + N * n) := by ring
    _ ≤ (30 + m * n + m) * N + (N + N * n) := Nat.add_le_add_right h _
    _ = _ := by ring

/-- Only the address widths add a logarithmic factor to initial space. -/
theorem inputSpace_le (m n N g v : ℕ) (hN : 1 ≤ N) :
    inputSpace m n N g v ≤ inputSpace m n 1 g v * N * (N.size + 1) := by
  let E := extent m n 1
  have h : extent m n N + n ≤ (E + n) * N := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (extent_le m n N hN) (Nat.le_mul_of_pos_right n hN)
  have sw : (extent m n N + n).size ≤ (E + n).size + N.size := by
    apply (Nat.size_le_size h).trans
    apply Nat.size_le.mpr
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ (Nat.lt_size_self _).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (Nat.two_pow_pos _))
  have pos : 1 ≤ (E + n).size := Nat.size_pos.mpr (by unfold E extent; omega)
  have grow : 2 * (extent m n N + n).size + g + v + 1 ≤
      (2 * (E + n).size + g + v + 1) * (N.size + 1) := by
    have := Nat.mul_le_mul_right N.size (by omega : 2 ≤ 2 * (E + n).size + g + v + 1)
    rw [Nat.mul_succ]
    omega
  exact (Nat.mul_le_mul (extent_le m n N hN) grow).trans_eq (by unfold inputSpace E; ring)

variable {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)

/-- A clean initial memory exists for every candidate list. It does not
need an oracle for the scores or an optimal vector to initialize the table. -/
theorem clean_placement (zs : List (Fin n → ℤ)) :
    let N := zs.length
    ∃ mem, Header mem (compact m n N) m n 30 N ∧
      Cleared B t mem (compact m n N) 30 zs ∧ Clean mem m n N := by
  let d := denominator B t
  obtain ⟨mem, header, data, low, high⟩ := exists_placement
    (fun i j => clear d (B i j)) (fun i => clear d (t i)) zs
  exact ⟨mem, header, data, low, high⟩

/-- Simultaneous time and peak bounds from the actual cleared operand widths.
The cost of constructing this clean input is outside the measured execution. -/
theorem run_clean_resident (x : Fin n → ℤ) (xs : List (Fin n → ℤ)) {mem : Memory} {g v : ℕ}
    (h : Header mem (compact m n (x :: xs).length) m n 30 (x :: xs).length)
    (d : Cleared B t mem (compact m n (x :: xs).length) 30 (x :: xs))
    (clean : Clean mem m n (x :: xs).length)
    (matrix : ∀ i j, bits (clear (denominator B t) (B i j)) ≤ g)
    (target : ∀ i, bits (clear (denominator B t) (t i)) ≤ g)
    (coeff : ∀ z ∈ x :: xs, ∀ j, bits (z j) ≤ v) :
    let N := (x :: xs).length
    ∃ r i z, run host (steps m n N + 1) (init mem) = PMF.pure r ∧ r.halted = true ∧
      r.mem 3 = ↑(i : ℕ) ∧ r.mem 2 = key B t z ∧ (x :: xs)[i]? = some z ∧
      FirstAt (squared B t) (x :: xs) i ∧
      ((∀ y, squared B t z ≤ squared B t y) ↔
        ∃ a ∈ x :: xs, ∀ y, squared B t a ≤ squared B t y) ∧
      (∀ j : Fin n, r.mem ((compact m n N).coeff + i * n + j.val) = z j) ∧
      (∀ a, 30 + N ≤ a → r.mem a = mem a) ∧
      r.time ≤ cost m n 1 g v * N * (N.size + 1) ^ 2 ∧
      r.peak ≤ inputSpace m n 1 g v * N * (N.size + 1) + 2 * r.time := by
  intro N
  have hN : 1 ≤ N := Nat.succ_pos _
  obtain ⟨r, i, z, law, halt, idx, val, found, first, hit, frame, time, peak⟩ :=
    compact_select_resident B t x xs h d matrix target coeff
  unfold Cleared at d
  dsimp only at d
  have packed := space_le h d clean matrix target coeff
  refine ⟨r, i, z, law, halt, idx, val, found, first, hit, ?_, frame,
    time.trans (cost_le_singleton_mul m n N g v hN),
    peak.trans (Nat.add_le_add_right (packed.trans (inputSpace_le m n N g v hN)) _)⟩
  intro j
  have lo := d.coeffLow
  rw [frame _ (lo.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))]
  exact d.coeff _ _ found j

/-- The same halting state witnesses the first minimum, the hit equivalence,
the exact index, preservation of the original records and both resource bounds.
Here g bounds the original numerators. Both singleton budgets use
`g + (denominator B t).size`, which can exceed the resident width. -/
theorem run_clean (x : Fin n → ℤ) (xs : List (Fin n → ℤ)) {mem : Memory} {g v : ℕ}
    (h : Header mem (compact m n (x :: xs).length) m n 30 (x :: xs).length)
    (d : Cleared B t mem (compact m n (x :: xs).length) 30 (x :: xs))
    (clean : Clean mem m n (x :: xs).length)
    (matrix : ∀ i j, (B i j).num.natAbs.size ≤ g)
    (target : ∀ i, (t i).num.natAbs.size ≤ g) (coeff : ∀ z ∈ x :: xs, ∀ j, bits (z j) ≤ v) :
    let N := (x :: xs).length
    let G := g + (denominator B t).size
    ∃ r i z, run host (steps m n N + 1) (init mem) = PMF.pure r ∧ r.halted = true ∧
      r.mem 3 = ↑(i : ℕ) ∧ r.mem 2 = key B t z ∧ (x :: xs)[i]? = some z ∧
      FirstAt (squared B t) (x :: xs) i ∧
      ((∀ y, squared B t z ≤ squared B t y) ↔
        ∃ a ∈ x :: xs, ∀ y, squared B t a ≤ squared B t y) ∧
      (∀ j : Fin n, r.mem ((compact m n N).coeff + i * n + j.val) = z j) ∧
      (∀ a, 30 + N ≤ a → r.mem a = mem a) ∧
      r.time ≤ cost m n 1 G v * N * (N.size + 1) ^ 2 ∧
      r.peak ≤ inputSpace m n 1 G v * N * (N.size + 1) + 2 * r.time :=
  run_clean_resident (g := g + (denominator B t).size) B t x xs h d clean
    (fun i j => (clear_size ..).trans (Nat.add_le_add_right (matrix i j) _))
    (fun i => (clear_size ..).trans (Nat.add_le_add_right (target i) _)) coeff

end CVPBase.Selection.Batch
