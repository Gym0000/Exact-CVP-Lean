import ExactCVP.ReleaseBudgetGate
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleaseSplit

/-!
# The value and width of the tile counter

The stream contains two *row* counts per group. The third dimension is
common to every group. No group needs to be nonempty, and partial blocks
are counted separately on each axis.
-/

namespace CVPRelease.TileCount
open CVP.BlockSearch
open BudgetGate

abbrev Rows := List (ℕ × ℕ)

def side (n : ℕ) : ℕ := 2 ^ (n / 10)

theorem side_pos (n : ℕ) : 0 < side n := Nat.two_pow_pos _

def volume (n v : ℕ) (row : ℕ × ℕ) : ℕ :=
  blocks row.1 (side n) * blocks row.2 (side n) * blocks v (side n)

def total (n v : ℕ) (xs : Rows) : ℕ := (xs.map (volume n v)).sum

/-- This specification refers to the lists actually traversed by Split. -/
def scheduleCount (n v : ℕ) (xs : Rows) : ℕ :=
  (xs.map fun row => (Split.schedule row.1 row.2 v (side n)).length).sum

theorem total_schedules (n v : ℕ) (xs : Rows) : total n v xs = scheduleCount n v xs := by
  simp only [total, scheduleCount, Split.schedule_length]
  rfl

theorem total_cons (n v : ℕ) (row : ℕ × ℕ) (xs : Rows) :
    total n v (row :: xs) = volume n v row + total n v xs := by
  simp [total]

theorem blocks_zero (n : ℕ) : blocks 0 (side n) = 0 := by
  unfold blocks
  rw [zero_add]
  exact Nat.div_eq_of_lt (Nat.sub_lt (side_pos n) (by decide))

theorem total_zero_right (n : ℕ) (xs : Rows) : total n 0 xs = 0 := by
  induction xs with
  | nil => rfl
  | cons row xs ih => simp [total_cons, ih, volume, blocks_zero]

theorem blocks_le (n x : ℕ) : blocks x (side n) ≤ x := by
  cases x with
  | zero => exact (blocks_zero n).le
  | succ x => exact (Chunks.block_count_bounds (Nat.succ_pos x) (side_pos n)).2

/-- The four factors are the group count and the three row counts. -/
def countBits (b : ℕ) := 4 * (b + 1)

structure Fields (b : ℕ) (xs : Rows) : Prop where
  length : xs.length < 2^b
  rows : ∀ row ∈ xs, row.1 < 2^b ∧ row.2 < 2^b

variable {b n v x y : ℕ} {xs : Rows}

theorem Fields.tail {row : ℕ × ℕ} (h : Fields b (row :: xs)) : Fields b xs :=
  ⟨(Nat.lt_succ_self _).trans h.length, fun r hr => h.rows r (List.mem_cons_of_mem _ hr)⟩

theorem extend_field (h : x < 2^b) : x < 2^countBits b :=
  h.trans_le (Nat.pow_le_pow_right (by decide) (by unfold countBits; omega))

theorem widenFits {d : Request} (fit : d.Fits b) : d.Fits (countBits b) :=
  ⟨fit.hmin, fit.qmin, extend_field fit.h, extend_field fit.q, extend_field fit.u,
   extend_field fit.v, extend_field fit.pairs⟩

theorem area_le (n : ℕ) (hx : x < 2^b) (hy : y < 2^b) :
    blocks x (side n) * blocks y (side n) ≤ 2^(b+b) := by
  rw [pow_add]
  exact Nat.mul_le_mul ((blocks_le n x).trans hx.le) ((blocks_le n y).trans hy.le)

theorem volume_le (n : ℕ) (hv : v < 2^b) {row : ℕ × ℕ}
    (hr : row.1 < 2^b ∧ row.2 < 2^b) : volume n v row ≤ 2^(b+b+b) := by
  rw [pow_add _ (b+b)]
  exact Nat.mul_le_mul (area_le n hr.1 hr.2) ((blocks_le n v).trans hv.le)

/-- The bound is also valid for any suffix, independently of the accumulator. -/
theorem total_le (n : ℕ) (hv : v < 2^b) (h : Fields b xs) :
    total n v xs ≤ xs.length * 2^(b+b+b) := by
  induction xs with
  | nil => simp [total]
  | cons row xs ih =>
    rw [total_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih h.tail) (volume_le n hv (h.rows _ List.mem_cons_self))

theorem total_lt (n : ℕ) (hv : v < 2^b) (h : Fields b xs) :
    total n v xs < 2^countBits b := by
  calc
    total n v xs ≤ xs.length * 2^(b+b+b) := total_le n hv h
    _ ≤ 2^b * 2^(b+b+b) := Nat.mul_le_mul_right _ h.length.le
    _ < 2^countBits b := by
      rw [← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by unfold countBits; omega)

/-- Addition of the precomputed bias followed by signed Euclidean division
computes the natural ceiling, including when the input is zero. -/
theorem ceil_eq (n x : ℕ) :
    ((x : ℤ) + ((side n - 1 : ℕ) : ℤ)) / (side n : ℤ) = (blocks x (side n) : ℤ) := by
  rw [← Nat.cast_add, ← Int.natCast_ediv, blocks,
    Nat.add_sub_assoc (side_pos n) x]

theorem numerator_lt (n : ℕ) (hx : x < 2^b) :
    x + (side n - 1) < 2^(n+countBits b+1) := by
  have hx' := hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (show b ≤ n + countBits b by unfold countBits; omega))
  have hs : side n ≤ 2^(n+countBits b) :=
    Nat.pow_le_pow_right (by decide) (by omega : n / 10 ≤ n + countBits b)
  rw [pow_succ]
  omega

#print axioms side
#print axioms volume
#print axioms total
#print axioms scheduleCount
#print axioms total_schedules
#print axioms total_lt
#print axioms ceil_eq

end CVPRelease.TileCount
