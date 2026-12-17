import ExactCVP.ReleaseSvcRateBudget

/-!
# Public grid parameters in the original CVP size

The target is counted in the input length. The row count, the entry
widths, the whole grid and the mobility height have uniform bounds
without an assumption relating the two independent rate arguments.
-/

namespace CVPRelease.SvcRate

open CVP.Parameters
open LinkRate (const_rate scale_rate mul_zero_rate length_rate rank_rate)
open Spec (Basis cvpBits svpBits)

variable {m n L : ℕ}

theorem basis_length_le (A : Basis m n) (t : Fin m → ℚ) :
    (svpBits A).length ≤ (cvpBits A t).length := by
  rw [Wire.cvpBits_length, Wire.svpBits_length]
  exact Nat.le_add_right ..

private theorem maxOf_le {d : ℕ} (f : Fin d → ℕ) (h : ∀ i, f i ≤ L) :
    Grid.maxOf f ≤ L := by
  have aux (xs : List ℕ) (hx : ∀ x ∈ xs, x ≤ L) : xs.foldr Nat.max 0 ≤ L := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      exact max_le (hx x List.mem_cons_self) (ih fun y hy => hx y (List.mem_cons_of_mem _ hy))
  apply aux
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact h i

/-- A zero numerator still gets one bit in the grid convention. -/
theorem entryBits_le (A : Basis m n) (t : Fin m → ℚ) :
    Grid.entryBits A ≤ (cvpBits A t).length := by
  apply maxOf_le
  intro i
  apply maxOf_le
  intro j
  have h := Wire.cvpBits_matrix_size A t i j
  have hd := Nat.size_pos.mpr (A i j).den_pos
  apply max_le
  · by_cases hz : (A i j).num.natAbs = 0
    · rw [hz, show Nat.log2 0 = 0 by decide]
      omega
    exact (Nat.log2_lt hz).mpr (Nat.size_le.mp (by omega))
  · exact (Nat.log2_lt (A i j).den_pos.ne').mpr (Nat.size_le.mp (by omega))

/-- Envelope for the height of the rational grid. -/
def gridHeight (n L : ℕ) := Grid.matrixHeight L n L

/-- Number of possible grid positions before forming pairs. -/
def gridSize (n L : ℕ) := Grid.steps n (gridHeight n L) + 1

/-- Exponent for the clipping radius on the whole grid. -/
def radius (n L : ℕ) := n + 2 + Grid.storedBits n (gridHeight n L)

/-- A common height for the flat tapes, including both dyadic bins. -/
def tapeHeight (n L : ℕ) := Rect.ballExponent n L (radius n L)

theorem gridHeight_rate : HasRate gridHeight 0 := by
  have den := constant_one.add (mul_zero_rate length_rate
    ((const_rate 2).add (mul_zero_rate rank_rate length_rate)))
  exact (den.add rank_rate).add (((const_rate 2).add rank_rate).add
    (length_rate.add length_rate))

theorem gridSteps_rate : HasRate (fun n L => Grid.steps n (gridHeight n L)) 0 :=
  mul_zero_rate (scale_rate 2 rank_rate) gridHeight_rate

theorem gridSize_rate : HasRate gridSize 0 := gridSteps_rate.add constant_one

theorem radius_rate : HasRate radius 0 :=
  (rank_rate.add (const_rate 2)).add ((gridHeight_rate.add constant_one).add
    (mul_zero_rate ((scale_rate 2 rank_rate).add constant_one) gridSteps_rate))

theorem tapeHeight_rate : HasRate tapeHeight 0 :=
  mul_zero_rate rank_rate ((length_rate.add radius_rate).add (const_rate 2))

/-- Even the entire reserved tape is of rate zero, without averaging over
the short branches. This counts bits and does not price other host instructions. -/
theorem tape_length_rate {H : Cost} (hh : HasRate H 0) :
    HasRate (fun n L => NetTape.length n (H n L)) 0 := by
  have words : HasRate (fun n L => Nat.clog 2 (H n L + 1)) 0 := by
    simp only [← Moves.bits_eq_clog, Moves.bits_eq]
    exact LinkRate.addressBits_rate hh
  simp only [NetTape.length_eq]
  exact (((scale_rate 2 words).add (hh.add (const_rate 16))).add
    (mul_zero_rate rank_rate (hh.add (const_rate 17)))).add (hh.add constant_one)

variable (A : Basis m n) (t : Fin m → ℚ)

theorem gridHeight_le :
    Grid.matrixHeight m n (Grid.entryBits A) ≤ gridHeight n (cvpBits A t).length := by
  have hm := Wire.cvpBits_rows_le_length A t
  have he := entryBits_le A t
  unfold gridHeight Grid.matrixHeight Grid.height Grid.denomBits
  gcongr

theorem gridSize_le :
    (Grid.squares (Grid.matrixGrid A)).length ≤ gridSize n (cvpBits A t).length := by
  rw [Grid.squares_length, Grid.matrixGrid, Grid.grid_length]
  unfold gridSize Grid.steps
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (gridHeight_le A t)) _

theorem gridExponent_le : Moves.gridExponent A ≤ radius n (cvpBits A t).length := by
  have hh := gridHeight_le A t
  unfold Moves.gridExponent radius Grid.storedBits Grid.steps
  gcongr

/-- The height computed by the executable movement driver, at the actual
public radius, fits the original-input envelope. -/
theorem tapeHeight_le :
    Moves.height A (Moves.gridExponent A) ≤ tapeHeight n (cvpBits A t).length := by
  rw [Moves.height_eq]
  unfold Weak.height tapeHeight Rect.ballExponent
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add (basis_length_le A t) (gridExponent_le A t)) _)

/-- Increasing a height envelope also covers the rounded number of bins. -/
theorem repetitions_le {a b d k k' : ℕ} (hab : a ≤ b) (hk : k ≤ k') :
    Moves.repetitions a d k ≤ Moves.repetitions b d k' := by
  have bins : Range.binCount a ≤ Range.binCount b := by
    rw [Range.binCount_eq, Range.binCount_eq]
    exact Nat.pow_le_pow_right (by decide) (Nat.clog_mono_right 2 (Nat.succ_le_succ hab))
  rw [Moves.repetitions_eq, Moves.repetitions_eq]
  unfold Weak.tax
  gcongr

#print axioms Moves.height
#print axioms Moves.repetitions
#print axioms RobustNet.program
#print axioms tapeHeight_rate
#print axioms tape_length_rate
#print axioms tapeHeight_le

end CVPRelease.SvcRate
