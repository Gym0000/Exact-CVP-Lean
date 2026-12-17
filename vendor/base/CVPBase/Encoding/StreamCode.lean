/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Arithmetic.SignedField
public import CVPBase.Encoding.Framing

/-!
# A stream reader with a length check before every unary read

The input starts at the address in register 1 and has the bit length in
register 0. Register 6 holds its exclusive end. Register 7 is the output
cursor and register 8 the unit increment. At return, register 9 is the
success flag and register 11 counts the stored integers. The output starts
at address 30. The caller must reserve space below the source for it.
-/

@[expose] public section

namespace CVPBase.IntegerStream
open CVPMachine.Algorithm CVPBase.RAM

/-- The only call to the signed reader is shared by all records. On
truncation the partial record is discarded and register 9 is cleared. -/
def code (e : ℕ) : Program :=
  ([.add 6 1 0, .const 7 30, .const 8 1,
    .sub 9 6 1, .jmpPos 9 (e + 6), .jmpPos 8 (e + 41),
    .const 4 0,
    .sub 9 6 1, .sub 9 9 4, .sub 9 9 8, .jmpPos 9 (e + 12), .jmpPos 8 (e + 43),
    .load 2 1, .add 1 1 8, .sub 2 2 8, .jmpPos 2 (e + 17), .jmpPos 8 (e + 19),
    .add 4 4 8, .jmpPos 8 (e + 7)] : Program) ++
  (SignedField.code (e + 19) ++
   [.store 7 0, .add 7 7 8, .jmpPos 8 (e + 3),
    .const 9 1, .jmpPos 8 (e + 44), .const 9 0,
    .const 10 30, .sub 11 7 10])

/-- The size of the fragment does not depend on the number or width of fields. -/
@[simp] theorem code_length (e : ℕ) : (code e).length = 46 := rfl

/-- Uniform instruction charge for code, addresses and field widths bounded by w. -/
def rate (w : ℕ) := 32 + 16 * w

/-- Host placement and bit widths of absolute addresses. -/
structure Placed (P : Program) (e stop w : ℕ) : Prop where
  /-- Absolute jump targets refer to this host. -/
  text : Structured.At P e (code e)
  /-- Return position fits the code budget. -/
  pc : (e + 46).size ≤ w
  /-- The first address after the input fits the data budget. -/
  last : stop.size ≤ w

/-- The three stable registers shared by the header and digit readers. -/
structure Stable (stop dst : ℕ) (m : Memory) : Prop where
  /-- Exclusive source end. -/
  last : m 6 = ↑stop
  /-- First unused output cell. -/
  out : m 7 = ↑dst
  /-- Positive increment and unconditional branch register. -/
  one : m 8 = 1

/-- An input slice that is available for indirect reads. -/
def Slice (m : Memory) (a : ℕ) (xs : List Bool) : Prop :=
  ∀ j, ∀ hj : j < xs.length, m (a + j) = if xs[j] then 2 else 1

variable {P : Program} {e stop w dst a : ℕ} {m r : Memory} {xs ys : List Bool}

/-- Fetch the instruction at a fixed offset from the enclosing host. -/
theorem Placed.fetch (h : Placed P e stop w) (i : ℕ) (op : Instr)
    (eq : (code e)[i]? = some op) : P[e + i]? = some op :=
  (h.text i (List.getElem?_eq_some_iff.mp eq).choose).trans eq

/-- Bit width of any address through the exclusive source end. -/
theorem Placed.size (h : Placed P e stop w) {n : ℕ} (hn : n ≤ stop) : n.size ≤ w :=
  (Nat.size_le_size hn).trans h.last

/-- Bit width of a jump in the placed fragment. -/
theorem Placed.target (h : Placed P e stop w) {i : ℕ} (hi : i ≤ 46) : (e + i).size ≤ w :=
  (Nat.size_le_size (Nat.add_le_add_left hi e)).trans h.pc

/-- Unconditional jumps use the known positive increment, including both exits. -/
theorem Placed.jump (h : Placed P e stop w) (i j : ℕ)
    (op : (code e)[i]? = some (.jmpPos 8 (e + j))) (hj : j ≤ 46) (one : m 8 = 1) :
    Path P 12 (rate w) (e + i) m (e + j) m 1 := by
  refine .one (h.fetch i _ op) rfl ?_ ?_
  · simp [CVPMachine.RAM.Instr.exec, one]
  · change 5 + (e + j).size + bits (m 8) ≤ _
    rw [one]
    change 5 + (e + j).size + 1 ≤ rate w
    have := h.target hj
    unfold rate; omega

/-- Writes to scratch cells other than the three control registers. -/
theorem Stable.update (s : Stable stop dst m) (j : ℕ) (v : ℤ)
    (away : j ≠ 6 ∧ j ≠ 7 ∧ j ≠ 8) : Stable stop dst (m.update j v) := by
  obtain ⟨x, y, z⟩ := away
  exact ⟨by simp [Finsupp.update_apply, Ne.symm x, s.last],
    by simp [Finsupp.update_apply, Ne.symm y, s.out],
    by simp [Finsupp.update_apply, Ne.symm z, s.one]⟩

/-- The digit reader uses precisely registers 0 through 5 as scratch space. -/
theorem Stable.keep {i j k fee : ℕ} (s : Stable stop dst m)
    (p : Path P 6 fee i m j r k) : Stable stop dst r :=
  ⟨(p.frame le_rfl).trans s.last, (p.frame (by decide)).trans s.out,
    (p.frame (by decide)).trans s.one⟩

/-- Transfer the input predicate across any writes strictly below the slice. -/
theorem Slice.keep {i j k fee cap : ℕ} (input : Slice m a xs)
    (p : Path P cap fee i m j r k) (lo : cap ≤ a) : Slice r a xs :=
  fun b hb => (p.frame (by omega)).trans (input b hb)

/-- The next untouched slice begins after the consumed prefix. -/
theorem Slice.drop (input : Slice m a (xs ++ ys)) : Slice m (a + xs.length) ys := by
  intro j hj
  rw [Nat.add_assoc, input _ (by rw [List.length_append]; omega)]
  simp [List.getElem_append_right]

/-- Expose the magnitude and sign to the charged digit loop. -/
theorem Slice.field {neg : Bool} (input : Slice m a (xs ++ neg :: ys)) :
    SignedField.Tags m a xs neg := by
  constructor
  · intro i
    rw [input i.val (by rw [List.length_append]; omega), List.getElem_append_left i.isLt]
    rfl
  · simpa [List.getElem_append_right] using input xs.length (by simp)

end CVPBase.IntegerStream
