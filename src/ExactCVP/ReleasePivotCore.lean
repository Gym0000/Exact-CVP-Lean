import ExactCVP.ReleaseHKZBlock
import ExactCVP.ReleaseProjector
import ExactCVP.ReleaseTiny

/-!
# The integral suffix pivot

All indices here are local to the suffix. Its length can be any natural
number, in particular `n - j`. The empty active interval needs no special
matrix convention beyond the ordinary identity on its complement.
-/

namespace CVPRelease.Pivot

open LinftySVP.Layered.Main
open GS

variable {n a : ℕ}

/-- Maximum of the one-based positions of the nonzero entries in a list. -/
def extent (z : Fin n → ℤ) (xs : List (Fin n)) : ℕ :=
  xs.foldr (fun i k => if z i = 0 then k else max (i.val + 1) k) 0

/-- Length through the last nonzero coefficient, or zero for an empty support. -/
def active (z : Fin n → ℤ) : ℕ := extent z (List.finRange n)

/-- The input to C5. The out-of-range branch is unreachable by `active_le`. -/
def input (z : Fin n → ℤ) : Fin (active z) → ℤ :=
  fun i => if h : (oldOrder.toFun i).val < n then z ⟨(oldOrder.toFun i).val, h⟩ else 0

/-- Reindex the row and column coordinates of the resident C5 matrix separately. -/
def reorder (D : Matrix (Fin a) (Fin a) ℤ) : Matrix (Fin a) (Fin a) ℤ :=
  fun i j => D (oldOrder.toFun i) (newOrder.toFun j)

/-- Use the leading block of size `a` and leave every remaining coordinate alone. -/
def extend (n : ℕ) (A : Matrix (Fin a) (Fin a) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if hi : i.val < a then
    if hj : j.val < a then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
  else if i = j then 1 else 0

/-- Read the active matrix in actual suffix order, with the identity after it. -/
def restore (n : ℕ) (D : Matrix (Fin a) (Fin a) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  extend n (reorder D)

theorem extent_le_iff (z : Fin n → ℤ) (xs : List (Fin n)) (k : ℕ) :
    extent z xs ≤ k ↔ ∀ i ∈ xs, z i ≠ 0 → i.val < k := by
  induction xs with
  | nil => simp [extent]
  | cons i xs ih =>
    change (if z i = 0 then extent z xs else max (i.val + 1) (extent z xs)) ≤ k ↔ _
    by_cases hi : z i = 0 <;> simp [hi, max_le_iff, ih]

theorem active_le_iff (z : Fin n → ℤ) (k : ℕ) :
    active z ≤ k ↔ ∀ i, z i ≠ 0 → i.val < k := by
  simp [active, extent_le_iff]

theorem active_le (z : Fin n → ℤ) : active z ≤ n :=
  (active_le_iff z n).mpr fun i _ => i.isLt

theorem zero_of_active_le (z : Fin n → ℤ) (i : Fin n) (h : active z ≤ i.val) : z i = 0 :=
  by_contra fun hi => (Nat.not_lt.mpr h) ((active_le_iff z _).mp le_rfl i hi)

@[simp] theorem active_eq_zero_iff (z : Fin n → ℤ) : active z = 0 ↔ z = 0 := by
  constructor
  · intro h
    exact funext fun i => zero_of_active_le z i (h ▸ Nat.zero_le _)
  · rintro rfl
    exact Nat.eq_zero_of_le_zero ((active_le_iff _ _).mpr fun i hi => (hi rfl).elim)

theorem active_pos {z : Fin n → ℤ} (hz : z ≠ 0) : 0 < active z :=
  Nat.pos_of_ne_zero (mt (active_eq_zero_iff z).mp hz)

theorem dim_pos {z : Fin n → ℤ} (hz : z ≠ 0) : 0 < n :=
  (active_pos hz).trans_le (active_le z)

/-- The cutoff is exactly the successor of the last nonzero occurrence. -/
theorem active_eq_succ_iff (z : Fin n → ℤ) (i : Fin n) :
    active z = i.val + 1 ↔ z i ≠ 0 ∧ ∀ k : Fin n, i < k → z k = 0 := by
  constructor
  · intro he
    refine ⟨?_,fun k hk => zero_of_active_le z k (he.symm ▸ hk)⟩
    intro hi
    have bad : active z ≤ i.val := by
      refine (active_le_iff z _).mpr fun k hk => ?_
      have lt := (active_le_iff z _).mp le_rfl k hk
      have ne : k.val ≠ i.val := fun e => hk ((Fin.ext e).symm ▸ hi)
      omega
    omega
  · rintro ⟨hi,tail⟩
    have lower := (active_le_iff z _).mp le_rfl i hi
    refine Nat.le_antisymm ((active_le_iff z _).mpr fun k hk => ?_) lower
    exact Nat.lt_succ_of_le (le_of_not_gt fun lt => hk (tail k lt))

theorem input_apply (z : Fin n → ℤ) (i : Fin (active z)) :
    input z i = z (Fin.castLE (active_le z) (oldOrder i)) := by
  change (if h : (oldOrder i).val < n then z ⟨(oldOrder i).val,h⟩ else 0) = _
  rw [dite_eq_left ((oldOrder i).isLt.trans_le (active_le z))]
  rfl

theorem input_oldOrder (z : Fin n → ℤ) (i : Fin (active z)) :
    input z (oldOrder i) = z (Fin.castLE (active_le z) i) := by
  rw [input_apply, oldOrder_oldOrder]

/-- The reversal starts at the last nonzero occurrence, including for a singleton. -/
theorem input_first {z : Fin n → ℤ} (hz : z ≠ 0) :
    input z ⟨0,active_pos hz⟩ ≠ 0 := by
  rw [input_apply]
  refine ((active_eq_succ_iff z _).mp ?_).1
  rw [Fin.val_castLE, oldOrder_val]
  dsimp
  have := active_pos hz
  omega

/-- Trimming and reversing do not change the normalized integer gcd. -/
theorem gcd_input (z : Fin n → ℤ) :
    Finset.univ.gcd (input z) = Finset.univ.gcd z := by
  apply Int.dvd_antisymm Finset.Int.finsetGcd_nonneg Finset.Int.finsetGcd_nonneg
  · apply Finset.dvd_gcd
    intro i _
    by_cases h : i.val < active z
    · have hi := Finset.gcd_dvd (f := input z)
        (Finset.mem_univ (oldOrder (⟨i.val,h⟩ : Fin (active z))))
      rw [input_oldOrder] at hi
      exact hi
    · rw [zero_of_active_le z i (le_of_not_gt h)]
      exact dvd_zero _
  · apply Finset.dvd_gcd
    intro i _
    rw [input_apply]
    exact Finset.gcd_dvd (Finset.mem_univ _)

theorem gcd_pos {z : Fin n → ℤ} (hz : z ≠ 0) : 0 < Finset.univ.gcd z := by
  refine lt_of_le_of_ne Finset.Int.finsetGcd_nonneg ?_
  intro h
  exact hz (funext fun i => Finset.gcd_eq_zero_iff.mp h.symm i (Finset.mem_univ i))

/-- Materialize the table at each fold step. Constructing arrays via `List.ofFn`
keeps the executable independent of proof axioms in vector indexing. -/
@[noinline] def table (A : Fin a → Fin a → ℤ) : Fin a → Fin a → ℤ :=
  let rows := (List.ofFn fun i => (List.ofFn (A i)).toArray).toArray
  fun i j => (rows.getD i.val #[]).getD j.val 0

theorem table_eq (A : Fin a → Fin a → ℤ) : table A = A := by
  funext i j
  simp [table, Array.getD]

/-- The C5 fold with an axiom-free table representation. This uses precisely
the same initial sign, skipped entries, quotients and Bézout coefficients. -/
def complete (z : Fin a → ℤ) : Matrix (Fin a) (Fin a) ℤ :=
  if ha : 0 < a then
    let o : Fin a := ⟨0,ha⟩
    let init : C5.Change a := fun i j => if i = o ∧ j = o then
      (if z o < 0 then -1 else 1) else if i = j then 1 else 0
    ((List.finRange a).foldl (fun (acc : ℤ × C5.Change a) j =>
      if j = o ∨ z j = 0 then acc else
        let x := acc.1
        let y := z j
        let g : ℤ := Int.gcd x y
        let u := Int.gcdA x y
        let v := Int.gcdB x y
        let W := acc.2
        (g, table fun i l =>
          if l = o then W i o * (x/g) + W i j * (y/g)
          else if l = j then -W i o * v + W i j * u else W i l))
      ((z o).natAbs, init)).2
  else fun i j => if i = j then 1 else 0

theorem complete_eq (z : Fin a → ℤ) : complete z = C5.completion z := by
  simp only [complete, C5.completion, table_eq, C5.matrixView_read]
  rfl

/-- Total integer pivot in actual suffix coordinates. -/
def pivot (z : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  restore n (complete (input z))

/-- Equality of the entire matrix with the reordered, extended host completion. -/
theorem pivot_eq (z : Fin n → ℤ) : pivot z = restore n (C5.completion (input z)) := by
  rw [pivot, complete_eq]

#print axioms extent
#print axioms active
#print axioms input
#print axioms reorder
#print axioms extend
#print axioms restore
#print axioms table
#print axioms complete
#print axioms pivot
#print axioms input_first
#print axioms gcd_input
#print axioms pivot_eq

end CVPRelease.Pivot
