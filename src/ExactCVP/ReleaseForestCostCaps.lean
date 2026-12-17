import ExactCVP.ReleaseRecursive
import ExactCVP.ReleaseForestBound
import ExactCVP.ReleaseRegime
import ExactCVP.ReleaseLevelBits

/-!
# Budgets for one auxiliary forest

All levels share the original rank and the confidence parameter. The current
rank in these formulas is the rank *after* the caller's cut. The geometric
estimate below allows any positive drop, even a single column.
-/

namespace CVPRelease.ForestCost

open CVP.Parameters

/-- Records supplied to one tree, also its cap on raw root occurrences. -/
def treeCap (n m : ℕ) := Nat.pow 2 (m + 4 * Regime.pad n)

/-- Records supplied across the independent trees of one emit. -/
def rows (n b m : ℕ) :=
  Cover.repetitions m (Regime.pad n) b * treeCap n m

/-- Width of an index or a length, including the length at the cap. -/
def indexCap (n b m : ℕ) :=
  m + 5 * Regime.pad n + 4 + ScalarBounds.bits (m + Regime.pad n + b + 1)

/-- Mark bits for a table with length of width at most a. -/
def markCap (n a k H : ℕ) :=
  (Nat.pow n 3 + 2) * (2 * a + Nat.pow n 3 + 3) +
    k * ScalarBounds.tapeBound H (Nat.pow n 3)

/-- Per-record routing reservation for J generations, including the root. -/
def route (J : ℕ) := J * (2 * J + 1)

/-- A uniform reservation per record. Neither the number of repetitions
nor the full size of any table enters as a per-record factor. -/
def unitBits (n b H : ℕ) :=
  markCap n (indexCap n b n) n H + route (Regime.height n)

variable {n b m r k a H : ℕ}

theorem treeCap_eq (n m : ℕ) :
    treeCap n m = 2 ^ (m + 4 * padding n) := by
  rw [treeCap, Regime.pad_eq]
  rfl

theorem rows_eq (n b m : ℕ) :
    rows n b m = 16 * 2 ^ (m + 5 * padding n) * (m + padding n + b + 1) := by
  rw [rows, treeCap_eq, Cover.repetitions_eq, Regime.pad_eq,
    show m + 5 * padding n = padding n + (m + 4 * padding n) by omega, pow_add]
  ring

theorem rows_pos (n b m : ℕ) : 0 < rows n b m := by
  rw [rows_eq]
  positivity

theorem rows_mono (n b : ℕ) (h : r ≤ m) : rows n b r ≤ rows n b m := by
  rw [rows_eq, rows_eq]
  gcongr

/-- One rank drop pays for the entire smaller geometric tail. -/
theorem rows_double (n b : ℕ) (h : r < m) : 2 * rows n b r ≤ rows n b m := by
  refine le_trans ?_ (rows_mono n b h)
  rw [rows_eq, rows_eq, show r + 1 + 5 * padding n = r + 5 * padding n + 1 by omega,
    pow_succ]
  calc
    _ = 16 * (2 ^ (r + 5 * padding n) * 2) * (r + padding n + b + 1) := by ring
    _ ≤ _ := by gcongr; omega

theorem bits_mono (h : r ≤ m) : ScalarBounds.bits r ≤ ScalarBounds.bits m := by
  rw [ScalarBounds.bits_eq_size, ScalarBounds.bits_eq_size]
  exact Nat.size_le_size h

theorem indexCap_mono (n b : ℕ) (h : r ≤ m) : indexCap n b r ≤ indexCap n b m := by
  unfold indexCap
  exact Nat.add_le_add (by omega) (bits_mono (by omega))

theorem rows_lt (n b m : ℕ) : rows n b m < 2 ^ indexCap n b m := by
  rw [rows_eq, indexCap, Regime.pad_eq, pow_add _ _ (ScalarBounds.bits _), pow_add _ _ 4,
    ScalarBounds.bits_eq_size, Nat.mul_comm (2 ^ (m + 5 * padding n))]
  exact Nat.mul_lt_mul_of_pos_left (Nat.size_le.mp le_rfl) (by positivity)

theorem bits_le (h : r ≤ rows n b m) : ScalarBounds.bits r ≤ indexCap n b m := by
  rw [ScalarBounds.bits_eq_size]
  exact Nat.size_le.mpr (h.trans_lt (rows_lt ..))

theorem indexCap_eq (n b m : ℕ) :
    indexCap n b m = m + 5 * padding n + 4 + (m + padding n + b + 1).size := by
  rw [indexCap, Regime.pad_eq, ScalarBounds.bits_eq_size]

theorem tape_mono {w : ℕ} (p : ℕ) (h : w ≤ H) :
    ScalarBounds.tapeBound w p ≤ ScalarBounds.tapeBound H p := by
  unfold ScalarBounds.tapeBound
  exact Nat.mul_le_mul_left _ (by omega)

theorem markCap_mono {a' k' H' : ℕ} (n : ℕ) (ha : a ≤ a') (hk : k ≤ k') (hw : H ≤ H') :
    markCap n a k H ≤ markCap n a' k' H' :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul hk (tape_mono _ hw))

theorem route_mono {J D : ℕ} (h : J ≤ D) : route J ≤ route D :=
  Nat.mul_le_mul h (by omega)

/-- Explicit polynomial in the rank, length width, depth and scalar width. -/
theorem unitBits_eq (n b H : ℕ) :
    unitBits n b H =
      (n^3 + 2) * (2 * indexCap n b n + n^3 + 3) +
      n * ((18 * 3^16) * (n^3 + 3)^2 * (H + 4 * n^3 + 42)) +
      maxDepth n * (2 * maxDepth n + 1) := by
  rw [unitBits, markCap, ScalarBounds.tapeBound_eq, Regime.height_eq]
  rfl

theorem route_le_pad {c : Schedule} (ok : Regime.Valid c n) :
    route (Regime.height n) + 4 ≤ padding n := by
  rw [route, Regime.height_eq, Nat.mul_comm]
  exact ok.bits

#print axioms treeCap
#print axioms rows
#print axioms indexCap
#print axioms markCap
#print axioms route
#print axioms unitBits
#print axioms rows_double
#print axioms bits_le
#print axioms unitBits_eq
#print axioms treeCap_eq
#print axioms rows_eq
#print axioms rows_pos
#print axioms rows_mono
#print axioms bits_mono
#print axioms indexCap_mono
#print axioms rows_lt
#print axioms indexCap_eq
#print axioms tape_mono
#print axioms markCap_mono
#print axioms route_mono
#print axioms route_le_pad

end CVPRelease.ForestCost
