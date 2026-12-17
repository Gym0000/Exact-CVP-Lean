/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.AppendScore

/-!
# Producing a table of squared distances

The table is a writable region followed by the read-only operands. The
candidate vectors are contiguous, with the coefficient of column zero
first. The matrix and target are shared across all candidates.
-/

@[expose] public section

namespace CVPBase.Selection.Batch

open CVPMachine.Algorithm CVPBase.RAM CVPBase.Distance

/-- One fixed back edge reuses a single copy of the matrix program. -/
def producer (e : ℕ) : Program :=
  [.const 28 1, .const 29 0, .add 17 26 29, .add 24 27 29,
   .jmpPos 24 (e + 6), .jmpPos 28 (e + 45),
   .add 8 18 29, .add 9 19 29, .add 10 20 29, .add 11 21 29,
   .add 12 22 29, .add 13 23 29] ++ AppendScore.code (e + 12) ++
  [.add 17 17 28, .add 22 22 19, .sub 24 24 28, .jmpPos 28 (e + 4)]

/-- The exit jump transfers to the instruction just after the producer. -/
@[simp] theorem producer_length (e : ℕ) : (producer e).length = 45 := rfl

/-- Advance in the candidate array, leaving the matrix and target cursors fixed. -/
def shift (l : Rows.Layout) (delta : ℕ) : Rows.Layout :=
  { l with coeff := l.coeff + delta }

/-- The table occupies addresses below the three read-only regions.
Only the declared cells of the input regions need to be populated. -/
structure Data {m n : ℕ} (mem : Memory) (l : Rows.Layout) (limit : ℕ)
    (A : Fin m → Fin n → ℤ) (u : Fin m → ℤ) (zs : List (Fin n → ℤ)) : Prop where
  /-- Lower bound on the first matrix address. -/
  matrixLow : limit ≤ l.matrix
  /-- Lower bound on the target address. -/
  targetLow : limit ≤ l.target
  /-- Lower bound on the candidate address. -/
  coeffLow : limit ≤ l.coeff
  /-- Strided matrix rows. -/
  matrix : ∀ i j, mem (l.matrix + i.val * l.stride + j.val) = A i j
  /-- Contiguous target vector. -/
  target : ∀ i, mem (l.target + i.val) = u i
  /-- Each vector takes n cells. The table order also counts repeated occurrences. -/
  coeff : ∀ i z, zs[i]? = some z → ∀ j, mem (l.coeff + i * n + j.val) = z j

/-- Input registers on entry. Counts refer to the whole instance. -/
structure Header (mem : Memory) (l : Rows.Layout) (m n base count : ℕ) : Prop where
  /-- The writable table starts outside the registers. -/
  low : 30 ≤ base
  /-- Number of rows. -/
  rows : mem 18 = ↑m
  /-- Number of columns. -/
  cols : mem 19 = ↑n
  /-- Base address of the matrix. -/
  matrix : mem 20 = ↑l.matrix
  /-- Base address of the target. -/
  target : mem 21 = ↑l.target
  /-- Base address of the next vector. -/
  coeff : mem 22 = ↑l.coeff
  /-- Distance between consecutive row starts. -/
  stride : mem 23 = ↑l.stride
  /-- Base address of the score table, retained for the scanner. -/
  table : mem 26 = ↑base
  /-- Original table length, retained for the scanner. -/
  length : mem 27 = ↑count

/-- Persistent registers of the loop. Scratch cells 0–16 belong to the matrix call. -/
structure Ready (mem : Memory) (l : Rows.Layout) (m n base count pos left : ℕ) : Prop
    extends Header mem l m n base count where
  /-- Write cursor. -/
  cursor : mem 17 = ↑pos
  /-- Remaining number of vectors. -/
  remaining : mem 24 = ↑left
  /-- Constant for unconditional jumps and increments. -/
  one : mem 28 = 1
  /-- Zero operand for copies. -/
  zero : mem 29 = 0

/-- Address and arithmetic width. The table length affects the bit lengths of
the two final cursors, never the width of an individual residual. -/
def width (e : ℕ) (l : Rows.Layout) (m n base count g v : ℕ) : ℕ :=
  Rows.width (e + 12) (shift l (count * n)) m n g v +
    (e + 64).size + (base + count).size

/-- Common upper bounds for the producer and the following scan. -/
structure Bounds (e : ℕ) (l : Rows.Layout) (m n limit left g v w : ℕ) : Prop where
  /-- The last cursor bounds all candidate addresses used by inner calls. -/
  inner : Rows.width (e + 12) (shift l (left * n)) m n g v ≤ w
  /-- Maximum branch target of both fragments. -/
  code : (e + 64).size ≤ w
  /-- The input lower bound also bounds the one-past-the-end table cursor. -/
  table : limit.size ≤ w

variable {P : Program} {e m n base count g v w limit left pos : ℕ} {l : Rows.Layout}
  {mem mem' : Memory} {A : Fin m → Fin n → ℤ} {u : Fin m → ℤ}
  {z : Fin n → ℤ} {zs : List (Fin n → ℤ)}

/-- The initial width pays for the cursor just past the table, including when
that address is a power of two. -/
theorem bounds (e : ℕ) (l : Rows.Layout) (m n base count g v : ℕ) :
    Bounds e l m n (base + count) count g v (width e l m n base count g v) :=
  ⟨by unfold width; omega, by unfold width; omega, by unfold width; omega⟩

/-- Every table slot is disjoint from the input of the current scorer. -/
theorem Data.safe (d : Data mem l limit A u zs) (h : pos < limit) :
    l.Avoids m n pos :=
  .of_bounds (.inl (h.trans_le d.matrixLow)) (.inl (h.trans_le d.targetLow))
    (.inl (h.trans_le d.coeffLow))

/-- Move from the complete input array to the head record. -/
theorem Data.head (d : Data mem l limit A u (z :: zs)) (lo : 17 ≤ limit) :
    Rows.Data mem l A u z := by
  refine ⟨lo.trans d.matrixLow, lo.trans d.targetLow, lo.trans d.coeffLow,
    d.matrix, d.target, ?_⟩
  intro j
  simpa only [zero_mul, add_zero] using d.coeff 0 z rfl j

/-- Keep the remaining array without copying or changing its stride. -/
theorem Data.tail (d : Data mem l limit A u (z :: zs)) :
    Data mem (shift l n) limit A u zs := by
  refine ⟨d.matrixLow, d.targetLow, d.coeffLow.trans (Nat.le_add_right ..),
    d.matrix, d.target, ?_⟩
  intro i y hy j
  have h := d.coeff (i + 1) y hy j
  rw [Nat.succ_mul] at h
  simp only [shift]
  rw [show l.coeff + n + i * n = l.coeff + (i * n + n) by omega]
  exact h

/-- Even an indirect write below the table limit preserves the full remaining input. -/
theorem Data.keep (d : Data mem l limit A u zs) {a b k : ℕ}
    (h : Path P limit w a mem b mem' k) : Data mem' l limit A u zs := by
  have := d.matrixLow
  have := d.targetLow
  have := d.coeffLow
  refine ⟨d.matrixLow, d.targetLow, d.coeffLow, ?_, ?_, ?_⟩
  · intro i j
    rw [h.frame (by omega), d.matrix]
  · intro i
    rw [h.frame (by omega), d.target]
  · intro i y hy j
    rw [h.frame (by omega), d.coeff i y hy]

/-- The end of the candidate array stays fixed when one candidate is consumed. -/
theorem Bounds.tail (f : Bounds e l m n limit (left + 1) g v w) :
    Bounds e (shift l n) m n limit left g v w := by
  have eq : shift (shift l n) (left * n) = shift l ((left + 1) * n) := by
    simp only [shift, Nat.succ_mul]
    congr 1; omega
  exact ⟨by rw [eq]; exact f.inner, f.code, f.table⟩

/-- A current cursor never exceeds the final cursor used in the bound. -/
theorem Bounds.current (f : Bounds e l m n limit left g v w) :
    Rows.width (e + 12) l m n g v ≤ w := by
  have addr := Nat.size_le_size (by omega : l.coeff + n ≤ l.coeff + left * n + n)
  have hi := f.inner
  unfold Rows.width Row.width at hi ⊢
  simp only [shift] at hi
  omega

/-- Return a concrete fetch in the outer code image. -/
theorem fetch (h : Structured.At P e (producer e)) (i : ℕ) (op : Instr)
    (hc : (producer e)[i]? = some op) : P[e + i]? = some op :=
  (h i (List.getElem?_eq_some_iff.mp hc).choose).trans hc

end CVPBase.Selection.Batch
