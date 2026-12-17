/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Arithmetic.RowLoop

/-!
# A strided matrix on the sparse log-cost RAM

The caller supplies a row-major integer matrix, an integer target and an
integer coefficient vector. Each iteration calls the same copy of the
single-row program and adds its result to a running total. A stride allows
padding, and zero rows or zero columns need no special host program.
-/

@[expose] public section

namespace CVPBase.Distance.Rows

open CVPMachine.Algorithm CVPBase.RAM

/-- Input addresses. The matrix row pointer advances by the stride.
The target pointer advances by one. The coefficient vector is shared. -/
structure Layout where
  /-- First entry of the current matrix row. -/
  matrix : ℕ
  /-- Address of the matching target coordinate. -/
  target : ℕ
  /-- First coefficient of the vector used for every row. -/
  coeff : ℕ
  /-- Number of cells between the starts of consecutive matrix rows. -/
  stride : ℕ

/-- Pointer values for the unprocessed suffix of the matrix. -/
def Layout.next (l : Layout) : Layout :=
  { l with matrix := l.matrix + l.stride, target := l.target + 1 }

/-- Set the accumulator and constants, then either exit or call the inner loop.
The code is independent of matrix dimensions and entry widths. -/
def code (e : ℕ) : Program :=
  [.const 14 0, .const 15 1, .const 16 0,
   .jmpPos 8 (e + 5), .jmpPos 15 (e + 28),
   .add 0 9 16, .add 1 10 16, .add 2 12 16, .load 3 11] ++
  Row.code (e + 9) ++
  [.add 14 14 4, .add 10 10 13, .add 11 11 15, .sub 8 8 15, .jmpPos 15 (e + 3)]

/-- A single copy of the 14-instruction dot product serves all rows. -/
@[simp] theorem code_length (e : ℕ) : (code e).length = 28 := rfl

/-- Rows, target and coefficients are read-only during a call. The input
predicates permit aliasing when all aliased entries agree. -/
structure Data {m n : ℕ} (mem : Memory) (l : Layout) (A : Fin m → Fin n → ℤ)
    (u : Fin m → ℤ) (z : Fin n → ℤ) : Prop where
  /-- The matrix does not overlap the 17 registers. -/
  matrixLow : 17 ≤ l.matrix
  /-- The target does not overlap the registers. -/
  targetLow : 17 ≤ l.target
  /-- The coefficient vector does not overlap the registers. -/
  coeffLow : 17 ≤ l.coeff
  /-- Matrix cells use the specified row stride. -/
  matrix : ∀ i j, mem (l.matrix + i.val * l.stride + j.val) = A i j
  /-- There is one contiguous target coordinate per row. -/
  target : ∀ i, mem (l.target + i.val) = u i
  /-- The coefficients are contiguous and in column order. -/
  coeff : ∀ j, mem (l.coeff + j.val) = z j

/-- Input registers. Scratch registers on either side may contain arbitrary values. -/
structure Header (mem : Memory) (l : Layout) (m n : ℕ) : Prop where
  /-- Remaining row count. -/
  rows : mem 8 = ↑m
  /-- Shared column count. -/
  cols : mem 9 = ↑n
  /-- Current matrix row pointer. -/
  matrix : mem 10 = ↑l.matrix
  /-- Current target pointer. -/
  target : mem 11 = ↑l.target
  /-- Coefficient base. -/
  coeff : mem 12 = ↑l.coeff
  /-- Matrix row stride. -/
  stride : mem 13 = ↑l.stride

/-- Loop invariant at the branch on the remaining row count. -/
structure Ready (mem : Memory) (l : Layout) (m n : ℕ) (acc : ℤ) : Prop
    extends Header mem l m n where
  /-- Sum for exactly the processed prefix. -/
  total : mem 14 = acc
  /-- Unit used for pointer arithmetic and control transfers. -/
  one : mem 15 = 1
  /-- Zero used to copy register values. -/
  zero : mem 16 = 0

/-- One register-width bound for the enclosing loop and every call.
The final summand accounts for the sum of squares. -/
def width (e : ℕ) (l : Layout) (m n g v : ℕ) : ℕ :=
  Row.width (e + 9) (l.matrix + m * l.stride) l.coeff n g v +
    (e + 28).size + (l.target + m).size + l.stride.size +
    (m.size + 2 * (n.size + (g + v) + 1))

/-- Width facts inherited by all suffixes. -/
structure Bounds (l : Layout) (m n e g v w : ℕ) : Prop where
  /-- The largest row address suffices for all inner calls. -/
  inner : Row.width (e + 9) (l.matrix + m * l.stride) l.coeff n g v ≤ w
  /-- The final return address bounds both outer jumps. -/
  jump : (e + 28).size ≤ w
  /-- The end of the target array bounds its cursor and the remaining count. -/
  target : (l.target + m).size ≤ w
  /-- The stride itself is a charged operand. -/
  stride : l.stride.size ≤ w

variable {P : Program} {e a b g v w m n : ℕ} {l : Layout} {mem mem' : Memory}
  {z : Fin n → ℤ}

/-- The displayed uniform bound discharges all the address and inner-loop conditions. -/
theorem bounds (e : ℕ) (l : Layout) (m n g v : ℕ) :
    Bounds l m n e g v (width e l m n g v) := by
  constructor <;> unfold width <;> omega

/-- Advancing the two cursors leaves both end addresses unchanged. -/
theorem Bounds.next (h : Bounds l (m + 1) n e g v w) :
    Bounds l.next m n e g v w := by
  have hm : l.next.matrix + m * l.next.stride = l.matrix + (m + 1) * l.stride := by
    simp only [Layout.next, Nat.succ_mul]
    omega
  have ht : l.next.target + m = l.target + (m + 1) := by simp only [Layout.next]; omega
  exact ⟨by rw [hm]; exact h.inner, h.jump, by rw [ht]; exact h.target, h.stride⟩

/-- Charge one row at its current base address under the common bound. -/
theorem Bounds.row (h : Bounds l m n e g v w) :
    Row.width (e + 9) l.matrix l.coeff n g v ≤ w := by
  have addr := Nat.size_le_size (by omega : l.matrix + n ≤ l.matrix + m * l.stride + n)
  exact le_trans (by unfold Row.width; omega) h.inner

/-- The read-only input representation survives every path with this register bound. -/
theorem Data.keep {A : Fin m → Fin n → ℤ} {u : Fin m → ℤ}
    (d : Data mem l A u z) {k : ℕ} (h : Path P 17 w a mem b mem' k) :
    Data mem' l A u z := by
  have h₁ := d.matrixLow
  have h₂ := d.targetLow
  have h₃ := d.coeffLow
  exact ⟨h₁, h₂, h₃, fun i j => (h.frame (by omega)).trans (d.matrix i j),
    fun i => (h.frame (by omega)).trans (d.target i),
    fun j => (h.frame (by omega)).trans (d.coeff j)⟩

/-- Discard the first row without allocating a new matrix or target. -/
theorem Data.next {A : Fin (m + 1) → Fin n → ℤ} {u : Fin (m + 1) → ℤ}
    (d : Data mem l A u z) :
    Data mem l.next (fun i : Fin m => A i.succ) (fun i => u i.succ) z := by
  refine ⟨d.matrixLow.trans (Nat.le_add_right ..), d.targetLow.trans (Nat.le_succ _),
    d.coeffLow, ?_, ?_, d.coeff⟩
  · intro i j
    rw [← d.matrix i.succ j]
    simp only [Layout.next, Fin.val_succ, Nat.succ_mul]
    congr 1; omega
  · intro i
    rw [← d.target i.succ]
    simp only [Layout.next, Fin.val_succ]
    congr 1; omega

/-- Recover the actual instruction from the caller's placement. -/
theorem fetch (h : Structured.At P e (code e)) (i : ℕ) (op : Instr)
    (atOffset : (code e)[i]? = some op) : P[e + i]? = some op :=
  (h i (List.getElem?_eq_some_iff.mp atOffset).choose).trans atOffset

end CVPBase.Distance.Rows
