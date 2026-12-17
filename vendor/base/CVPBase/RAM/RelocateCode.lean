/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.RAM.Path
public import CVPBase.RAM.Compat

/-!
# Moving a tagged input out of the register bank

The input initially occupies addresses 0 through L, with the length in
cell 0 and the bits encoded by 1 and 2. Even a temporary write of 1 to
a register can silently change an input bit. The program first frees
cells 0 through 8 without assuming any known leading bit, then copies
the remaining tags with a running cursor.

The header of the new buffer is immediately before its first tag. A
caller may overwrite the first 30 cells after the move. Parsing and
the placement of later arrays are separate operations.
-/

@[expose] public section

namespace CVPBase.RAM.Relocate
open CVPMachine.Algorithm

/-- First destination tag. In particular the header is above all 30
registers used by the batch selector, including for an empty input. -/
def base (n : ℕ) := max 32 (32 * n)

/-- Strict upper bound on writes, allowing all eight unconditional saves. -/
def limit (n : ℕ) := base n + max 8 n

/-- Width bound includes the return position and the last cursor increment. -/
def width (entry n : ℕ) := (entry + 42).size + (limit n).size

/-- The only nonlinear arithmetic instructions divide by or multiply by 32. -/
def rate (w : ℕ) := 32 + 8 * w

/-- The code size is fixed. At entry + 27 the low bank is safe to reuse.
At entry + 34 the loop either copies one more bit or returns. -/
def code (e : ℕ) : Program :=
  [.jmpPos 0 (e + 3), .const 1 32, .jmpPos 1 (e + 27)] ++
  List.replicate 5 (.add 0 0 0) ++
  [.store 0 1, .const 1 1,
   .add 0 0 1, .store 0 2, .add 0 0 1, .store 0 3,
   .add 0 0 1, .store 0 4, .add 0 0 1, .store 0 5,
   .add 0 0 1, .store 0 6, .add 0 0 1, .store 0 7,
   .add 0 0 1, .store 0 8,
   .const 1 32, .ediv 0 0 1, .mul 1 0 1,
   .const 2 1, .sub 3 1 2, .store 3 0, .const 4 8, .sub 5 0 4,
   .add 6 1 4, .const 7 9,
   .jmpPos 5 (e + 36), .jmpPos 2 (e + 42),
   .load 8 7, .store 6 8, .add 7 7 2, .add 6 6 2, .sub 5 5 2, .jmpPos 2 (e + 34)]

/-- Instruction count of the returning fragment. -/
@[simp] theorem code_length (e : ℕ) : (code e).length = 42 := rfl

/-- The saved header lies beyond the entire input, even at length one. -/
theorem separation (n : ℕ) : 30 ≤ base n - 1 ∧ n < base n - 1 := by
  unfold base
  omega

/-- A fixed number of extra bits suffices for the whole destination region. -/
theorem width_le (e n : ℕ) : width e n ≤ (e + 42).size + n.size + 6 := by
  have h : (limit n).size ≤ n.size + 6 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    have := Nat.lt_size_self n
    unfold limit base
    omega
  unfold width; omega

/-- A readable tagged buffer above the disposable register range. -/
structure Saved (xs : List Bool) (mem : Memory) : Prop where
  /-- The stored length, in a cell which survives reuse of register zero. -/
  header : mem (base xs.length - 1) = ↑xs.length
  /-- The tag of every individual occurrence, with no restriction on the bit pattern. -/
  tag : ∀ i : Fin xs.length, mem (base xs.length + i.val) = if xs[i] then 2 else 1

/-- Semantic observation of the new buffer through its own stored length. -/
def observe (b : ℕ) (mem : Memory) : List Bool :=
  List.ofFn fun i : Fin (mem (b - 1)).toNat => decide (mem (b + i.val) = 2)

/-- Reading back the relocated buffer recovers all bits in order. -/
theorem Saved.read {xs : List Bool} {mem : Memory} (h : Saved xs mem) :
    observe (base xs.length) mem = xs := by
  apply List.ext_getElem
  · simp [observe, h.header]
  · intro i hi hi'
    simp only [observe, List.getElem_ofFn]
    change decide (mem (base xs.length + i) = 2) = xs[i]
    rw [h.tag ⟨i, hi'⟩]
    change decide ((if xs[i] then (2 : ℤ) else 1) = 2) = xs[i]
    cases xs[i] <;> decide

/-- A later path may overwrite any register below the saved header. -/
theorem Saved.keep {xs : List Bool} {mem out : Memory} {P : Program} {e j k r cap : ℕ}
    (h : Saved xs mem) (low : cap ≤ base xs.length - 1) (path : Path P cap r e mem j out k) :
    Saved xs out :=
  ⟨(path.frame low).trans h.header, fun i => (path.frame (by omega)).trans (h.tag i)⟩

/-- Placement of the fragment and a common width for data and code positions. -/
structure Placed (P : Program) (e n w : ℕ) : Prop where
  /-- Fetched instructions belong to the enclosing program. -/
  text : Structured.At P e (code e)
  /-- All absolute branch targets fit. -/
  pc : (e + 42).size ≤ w
  /-- All addresses up to and including the end cursor fit. -/
  data : (limit n).size ≤ w

variable {P : Program} {e n w : ℕ}

/-- Read the instruction at a relative offset in the actual host. -/
theorem Placed.fetch (h : Placed P e n w) (i : ℕ) (op : Instr)
    (atOffset : (code e)[i]? = some op) : P[e + i]? = some op :=
  (h.text i (List.getElem?_eq_some_iff.mp atOffset).choose).trans atOffset

/-- Width of an address inside the writable prefix or its end cursor. -/
theorem Placed.size (h : Placed P e n w) {a : ℕ} (ha : a ≤ limit n) : a.size ≤ w :=
  (Nat.size_le_size ha).trans h.data

/-- Input length fits in the same width as the destination. -/
theorem Placed.len (h : Placed P e n w) : n.size ≤ w :=
  h.size (by unfold limit; omega)

/-- A non-header input cell holds either a tag or the default zero. -/
theorem tag_width (xs : List Bool) (a : ℕ) (ha : 0 < a) : bits (loadBits xs a) ≤ 2 := by
  by_cases inside : a ≤ xs.length
  · have eq := loadBits_bit xs ⟨a - 1, by omega⟩
    rw [show 1 + (⟨a - 1, by omega⟩ : Fin xs.length).val = a by simp; omega] at eq
    rw [eq]
    split <;> decide
  · have outside : a ∉ (loadBits xs).support :=
      fun ha' => inside (Nat.lt_succ_iff.mp (Finset.mem_range.mp (loadBits_support_subset xs ha')))
    rw [Finsupp.notMem_support_iff.mp outside]
    exact Nat.zero_le _

end CVPBase.RAM.Relocate
