/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Arithmetic.Width
public import CVPBase.RAM.Path
public import CVPBase.RAM.Compat

/-!
# Squared residual of a row on the log-cost RAM

Cells 0, 1, 2, 3 hold the length, the two base addresses and the target.
The program reads the two integer arrays in order and writes the squared
residual `(dot product - target)²` to cell 4. The arrays may overlap.
All addresses from 8 onwards are read-only.
-/

@[expose] public section

namespace CVPBase.Distance.Row
open CVPMachine.Algorithm CVPBase.RAM

/-- One fixed loop for every length, including zero. Branch targets
are relative to the placement in the host. -/
def code (e : ℕ) : Program := [
  .const 4 0, .const 5 1, .sub 4 4 3,
  .jmpPos 0 (e + 6), .mul 4 4 4, .jmpPos 5 (e + 14),
  .load 6 1, .load 7 2, .mul 6 6 7, .add 4 4 6,
  .add 1 1 5, .add 2 2 5, .sub 0 0 5, .jmpPos 5 (e + 3)]

/-- The row program has fixed size, independent of the number of columns. -/
@[simp] theorem length_code (e : ℕ) : (code e).length = 14 := rfl

/-- Uniform upper bound on an instruction charge, including multiplication. -/
def rate (w : ℕ) : ℕ := 16 + 2 * w + (w + 1) ^ 2

/-- A common bit bound for addresses, counters, inputs and the partial sum. -/
def width (e a b n g v : ℕ) : ℕ :=
  (e + 14).size + (a + n).size + (b + n).size + (n + 1).size + g + v

/-- The input lists may have different widths. -/
structure Layout {n : ℕ} (m : Memory) (a b : ℕ) (A z : Fin n → ℤ) : Prop where
  /-- The row starts above the eight working registers. -/
  rowLow : 8 ≤ a
  /-- The coefficient array starts above the working registers. -/
  coeffLow : 8 ≤ b
  /-- Consecutive cells at the first base address represent the matrix row. -/
  row : ∀ j, m (a + j.val) = A j
  /-- Consecutive cells at the second base address represent the coefficient vector. -/
  coeff : ∀ j, m (b + j.val) = z j

/-- State of the dot-product loop before testing the remaining length. -/
structure Ready (m : Memory) (a b n : ℕ) (s : ℤ) : Prop where
  /-- Number of coordinates left to visit. -/
  count : m 0 = ↑n
  /-- Address of the next matrix entry. -/
  row : m 1 = ↑a
  /-- Address of the next coefficient. -/
  coeff : m 2 = ↑b
  /-- Partial dot product minus the target coordinate. -/
  sum : m 4 = s
  /-- Unit increment shared by the pointer updates and the loop counter. -/
  one : m 5 = 1

/-- The numerical invariant also covers every partial accumulation in
the presence of cancellation. -/
structure Fits {n : ℕ} (a b w : ℕ) (A z : Fin n → ℤ) (s : ℤ) : Prop where
  /-- The one-past-the-end row address fits the bound. -/
  rowEnd : (a + n).size ≤ w
  /-- The one-past-the-end coefficient address fits the bound. -/
  coeffEnd : (b + n).size ≤ w
  /-- Every unread matrix entry fits the bound. -/
  row : ∀ j, bits (A j) ≤ w
  /-- Every unread coefficient fits the bound. -/
  coeff : ∀ j, bits (z j) ≤ w
  /-- Bound the accumulator and all remaining products before cancellation. -/
  budget : s.natAbs + (∑ j, (A j * z j).natAbs) < 2 ^ w

/-- The target and all absolute products fit the accumulator budget before the first load. -/
theorem fits_initial {n g v : ℕ} (A z : Fin n → ℤ) (t : ℤ) (e a b : ℕ)
    (ha : ∀ j, bits (A j) ≤ g) (hz : ∀ j, bits (z j) ≤ v) (ht : bits t ≤ g) :
    Fits a b (width e a b n g v) A z (-t) := by
  let w := width e a b n g v
  have hw : (n + 1).size + (g + v) ≤ w := by unfold w width; omega
  refine ⟨by unfold width; omega, by unfold width; omega, fun j => (ha j).trans (by omega),
    fun j => (hz j).trans (by omega), ?_⟩
  have terms : (∑ j, (A j * z j).natAbs) ≤ n * 2 ^ (g + v) := by
    have each (j : Fin n) (_ : j ∈ Finset.univ) : (A j * z j).natAbs ≤ 2 ^ (g + v) :=
      (Nat.size_le.mp ((mul_size ..).trans (Nat.add_le_add (ha j) (hz j)))).le
    simpa using Finset.sum_le_sum each
  have base : t.natAbs < 2 ^ (g + v) := Nat.size_le.mp (ht.trans (Nat.le_add_right ..))
  rw [Int.natAbs_neg]
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
  rw [pow_add]
  have bound := Nat.mul_le_mul_right (2 ^ (g + v)) (Nat.lt_size_self (n + 1)).le
  rw [Nat.succ_mul] at bound
  omega

/-- Consuming a pair of inputs preserves the width invariant even when signed products
cancel. -/
theorem Fits.tail {n a b w : ℕ} {A z : Fin (n + 1) → ℤ} {s : ℤ}
    (f : Fits a b w A z s) :
    Fits (a + 1) (b + 1) w (fun i : Fin n => A i.succ) (fun i => z i.succ)
      (s + A 0 * z 0) := by
  refine ⟨by rw [show a + 1 + n = a + (n + 1) by omega]; exact f.rowEnd,
    by rw [show b + 1 + n = b + (n + 1) by omega]; exact f.coeffEnd,
    fun i => f.row _, fun i => f.coeff _, ?_⟩
  have bud := f.budget
  rw [Fin.sum_univ_succ] at bud
  have := Int.natAbs_add_le s (A 0 * z 0)
  omega

/-- Instruction placement and address width in the enclosing program. -/
structure Placed (P : Program) (e w : ℕ) : Prop where
  /-- The fragment begins at the specified program counter. -/
  atCode : Structured.At P e (code e)
  /-- The return address bounds every branch destination. -/
  target : (e + 14).size ≤ w

variable {P : Program} {e w : ℕ}

/-- Translate an instruction offset into an actual fetch in the host program. -/
theorem Placed.fetch (h : Placed P e w) (i : ℕ) (op : Instr)
    (opAt : (code e)[i]? = some op) : P[e + i]? = some op :=
  (h.atCode i (List.getElem?_eq_some_iff.mp opAt).choose).trans opAt

/-- The last code address bounds the bit length of each branch destination. -/
theorem Placed.dest (h : Placed P e w) (j : ℕ) (hj : j ≤ 14) :
    addressBits (e + j) ≤ w :=
  (Nat.size_le_size (Nat.add_le_add_left hj e)).trans h.target

/-- Set up the counter increment and initialize the sum to the negated target. -/
theorem begin_row (h : Placed P e w) {m : Memory} {a b n : ℕ} {t : ℤ}
    (hc : m 0 = ↑n) (ha : m 1 = ↑a) (hb : m 2 = ↑b) (ht : m 3 = t)
    (tw : bits t ≤ w) :
    ∃ u, Path P 8 (rate w) e m (e + 3) u 3 ∧ Ready u a b n (-t) := by
  let r := m.update 4 0
  let q := r.update 5 1
  let u := q.update 4 (-t)
  have first : Path P 8 (rate w) e m (e + 1) r 1 := by
    refine .one (h.fetch 0 (.const 4 0) rfl) rfl rfl ?_
    change 4 ≤ rate w
    unfold rate; omega
  have second : Path P 8 (rate w) (e + 1) r (e + 2) q 1 := by
    refine .one (h.fetch 1 (.const 5 1) rfl) rfl rfl ?_
    change 5 ≤ rate w
    unfold rate; omega
  have zero : q 4 = 0 := by simp [q, r, Finsupp.update_apply]
  have input : q 3 = t := by simp [q, r, Finsupp.update_apply, ht]
  have third : Path P 8 (rate w) (e + 2) q (e + 3) u 1 := by
    refine .one (h.fetch 2 (.sub 4 4 3) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, zero, input, u]
    · change 9 + bits (q 4) + bits (q 3) ≤ rate w
      rw [zero, input]
      change 9 + 0 + bits t ≤ rate w
      unfold rate; omega
  refine ⟨u, (first.seq second).seq third, ?_⟩
  constructor <;> simp [u, q, r, Finsupp.update_apply, hc, ha, hb]

end CVPBase.Distance.Row
