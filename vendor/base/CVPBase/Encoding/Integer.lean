/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Basic

/-!
# Self-delimiting signed integers

A magnitude with k bits is written as k ones, one zero, the k bits in
most significant first order, and a sign bit. True denotes a negative
sign. The writer chooses a shortest magnitude. The reader also accepts
leading zeros and either sign for zero. There is no machine dependency.
-/

@[expose] public section

namespace CVPBase.Encoding

/-- One field, including the original choice of digit count and sign. -/
structure Signed where
  /-- Most significant bit first. -/
  digits : List Bool
  /-- Negate the magnitude if set. -/
  neg : Bool

/-- Interpret a field with an initially zero accumulator. -/
def Signed.integer (f : Signed) : ℤ :=
  let n := f.digits.foldl (fun x b => 2 * x + if b then 1 else 0) (0 : ℤ)
  if f.neg then -n else n

/-- Encode an integer using exactly its magnitude width. -/
def Signed.ofInt (z : ℤ) : Signed :=
  ⟨z.natAbs.bits.reverse, decide (z < 0)⟩

private theorem magnitude (n : ℕ) :
    n.bits.reverse.foldl (fun x b => 2 * x + if b then 1 else 0) (0 : ℤ) = ↑n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h, List.reverse_cons, List.foldl_append, ih]
    cases b <;> simp [Nat.bit]

/-- The shortest representation has the original integer value. -/
@[simp] theorem Signed.integer_ofInt (z : ℤ) : (ofInt z).integer = z := by
  simp only [integer, ofInt, magnitude, decide_eq_true_eq]
  split <;> omega

/-- The number of digits of a canonical field. -/
@[simp] theorem Signed.digits_length (z : ℤ) : (ofInt z).digits.length = z.natAbs.size := by
  simp [ofInt, Nat.size_eq_bits_len]

/-- Bits of a single delimited field, including its unary length and sign. -/
def Signed.wire (f : Signed) : List Bool :=
  List.replicate f.digits.length true ++ false :: (f.digits ++ [f.neg])

/-- The length prefix doubles the magnitude cost with two extra bits. -/
@[simp] theorem Signed.wire_length (f : Signed) : f.wire.length = 2 * f.digits.length + 2 := by
  simp [wire]; omega

/-- Concatenate the fields in order, without an external count. -/
def pack (fs : List Signed) : List Bool := fs.flatMap Signed.wire

/-- The empty sequence has no payload. -/
@[simp] theorem pack_nil : pack [] = [] := rfl

/-- The current field is followed immediately by the next length prefix. -/
@[simp] theorem pack_cons (f : Signed) (fs : List Signed) :
    pack (f :: fs) = f.wire ++ pack fs := rfl

/-- Independent blocks can be concatenated without changing their representation. -/
theorem pack_append (fs gs : List Signed) : pack (fs ++ gs) = pack fs ++ pack gs := by
  simp [pack]

/-- Even an empty magnitude requires a terminator and a sign. -/
theorem count_le (fs : List Signed) : 2 * fs.length ≤ (pack fs).length := by
  induction fs with
  | nil => simp
  | cons f fs ih => simp; omega

/-- The bit length is linear in the number of fields at fixed magnitude width. -/
theorem length_le (fs : List Signed) {k : ℕ} (h : ∀ f ∈ fs, f.digits.length ≤ k) :
    (pack fs).length ≤ fs.length * (2 * k + 2) := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp h
    have := ih tail
    rw [pack_cons, List.length_append, Signed.wire_length, List.length_cons, Nat.succ_mul fs.length]
    omega

/-- Canonical encoding of a list of integers. -/
def encode (zs : List ℤ) : List Bool := pack (zs.map Signed.ofInt)

/-- Canonical fields recover the input list in order, with duplicates. -/
@[simp] theorem integers_ofInt (zs : List ℤ) :
    (zs.map Signed.ofInt).map Signed.integer = zs := by
  simp [List.map_map, Function.comp_def]

end CVPBase.Encoding
