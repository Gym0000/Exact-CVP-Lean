/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Arithmetic.Rows
public import CVPBase.Selection.Write

/-!
# Preserving matrix inputs while writing a score

The matrix, target and coefficient vector can belong to a later call.
The caller checks the actual store address against each input that remains live.
Padding between matrix rows is available for writes.
-/

@[expose] public section

open CVPMachine.Algorithm

namespace CVPBase.Distance.Rows

/-- None of the input cells used by this layout occupies address `dst`. -/
structure Layout.Avoids (l : Layout) (m n dst : ℕ) : Prop where
  /-- The destination misses every column of every row. -/
  matrix : ∀ (i : Fin m) (j : Fin n), l.matrix + i.val * l.stride + j.val ≠ dst
  /-- The destination misses the target coordinates. -/
  target : ∀ i : Fin m, l.target + i.val ≠ dst
  /-- The destination misses the coefficient vector. -/
  coeff : ∀ j : Fin n, l.coeff + j.val ≠ dst

variable {m n dst : ℕ} {l : Layout}

/-- A sufficient check using just the start and end of each region.
The final matrix row can extend past the next row pointer when the stride is small. -/
theorem Layout.Avoids.of_bounds
    (matrix : dst < l.matrix ∨ l.matrix + (m - 1) * l.stride + n ≤ dst)
    (target : dst < l.target ∨ l.target + m ≤ dst)
    (coeff : dst < l.coeff ∨ l.coeff + n ≤ dst) :
    l.Avoids m n dst := by
  refine ⟨?_, fun i => by omega, fun j => by omega⟩
  intro i j
  have := Nat.mul_le_mul_right l.stride (by omega : i.val ≤ m - 1)
  omega

/-- A single update preserves all three inputs, including any aliased read-only cells. -/
theorem Data.update {mem : Memory} {A : Fin m → Fin n → ℤ} {u : Fin m → ℤ}
    {z : Fin n → ℤ} (d : Data mem l A u z) (safe : l.Avoids m n dst) (x : ℤ) :
    Data (mem.update dst x) l A u z := by
  refine ⟨d.matrixLow, d.targetLow, d.coeffLow, ?_, ?_, ?_⟩
  · intro i j
    rw [Finsupp.update_apply, ite_eq_right (safe.matrix i j), d.matrix]
  · intro i
    rw [Finsupp.update_apply, ite_eq_right (safe.target i), d.target]
  · intro j
    rw [Finsupp.update_apply, ite_eq_right (safe.coeff j), d.coeff]

end CVPBase.Distance.Rows

namespace CVPBase.Selection.Program

open CVPBase.Distance.Rows CVPBase.RAM

/-- Append one score by an actual indirect store. The same resulting memory holds
the extended prefix and the inputs for a subsequent matrix call. -/
theorem ScoresAt.store_next_preserving {mem : Memory} {b : ℕ} {xs : List ℤ} {x : ℤ}
    {P : Program} {pc p src limit m n : ℕ} {l : Layout} {A : Fin m → Fin n → ℤ}
    {u : Fin m → ℤ} {z : Fin n → ℤ} (table : ScoresAt mem b xs)
    (fetch : P[pc]? = some (.store p src)) (ptr : mem p = ↑(b + xs.length))
    (value : mem src = x) (bound : b + xs.length < limit)
    (inputs : Data mem l A u z) (safe : l.Avoids m n (b + xs.length)) :
    Path P limit (1 + addressBits p + addressBits src + (b + xs.length).size + bits x)
      pc mem (pc + 1) (mem.update (b + xs.length) x) 1 ∧
    ScoresAt (mem.update (b + xs.length) x) b (xs ++ [x]) ∧
    Data (mem.update (b + xs.length) x) l A u z := by
  obtain ⟨path, written⟩ := table.store_next fetch ptr value bound
  exact ⟨path, written, inputs.update safe x⟩

end CVPBase.Selection.Program
