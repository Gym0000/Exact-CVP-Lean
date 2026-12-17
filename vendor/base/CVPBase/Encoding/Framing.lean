/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Encoding.Integer

/-!
# Complete records and truncated tails

After reading k unary ones the next record still needs at least a zero,
k magnitude bits and a sign. A shorter suffix cannot produce a record,
regardless of its bit pattern.
-/

@[expose] public section

namespace CVPBase.Encoding

/-- A nonempty last record runs out of bits before it can be completed.
The lower bound ensures that the first k unary reads really are possible. -/
def Truncated (xs : List Bool) : Prop :=
  xs ≠ [] ∧ ∃ k rest, xs = List.replicate k true ++ rest ∧
    k ≤ rest.length ∧ rest.length ≤ k + 1

private theorem prefix_split (xs : List Bool) (k : ℕ) (hk : k ≤ xs.length) :
    ∃ i rest, xs = List.replicate i true ++ rest ∧ k + i ≤ rest.length ∧
      (rest.length ≤ k + i + 1 ∨ ∃ ys, rest = false :: ys ∧ k + i + 1 ≤ ys.length) := by
  induction xs generalizing k with
  | nil => exact ⟨0, [], rfl, hk, Or.inl (by simp)⟩
  | cons x xs ih =>
    by_cases short : (x :: xs).length ≤ k + 1
    · exact ⟨0, x :: xs, rfl, hk, Or.inl short⟩
    simp only [List.length_cons] at short
    cases x with
    | false => exact ⟨0, false :: xs, rfl, hk, Or.inr ⟨xs, rfl, by omega⟩⟩
    | true =>
      obtain ⟨i, rest, eq, enough, done⟩ := ih (k + 1) (by omega)
      refine ⟨i + 1, rest, by rw [List.replicate_succ, List.cons_append, ← eq], ?_⟩
      rw [show k + (i + 1) = k + 1 + i by omega]
      exact ⟨enough, done⟩

/-- Any nonempty input starts with a complete field or is already too short. -/
theorem first_record {xs : List Bool} (hne : xs ≠ []) :
    Truncated xs ∨ ∃ f : Signed, ∃ rest, xs = f.wire ++ rest := by
  obtain ⟨k, rest, eq, enough, h⟩ := prefix_split xs 0 (Nat.zero_le _)
  simp only [Nat.zero_add] at enough h
  rcases h with short | ⟨ys, rfl, room⟩
  · exact Or.inl ⟨hne, k, rest, eq, enough, short⟩
  have len : (ys.take k).length = k := by rw [List.length_take]; omega
  have split := List.take_append_drop k ys
  cases hd : ys.drop k with
  | nil =>
    have : (ys.drop k).length = ys.length - k := List.length_drop
    rw [hd, List.length_nil] at this
    omega
  | cons sign tail =>
    rw [hd] at split
    refine Or.inr ⟨⟨ys.take k, sign⟩, tail, ?_⟩
    simp only [Signed.wire, len, List.append_assoc, List.cons_append, List.nil_append, split, eq]

/-- Split any bit string at the first incomplete record. -/
theorem decompose (xs : List Bool) :
    ∃ fs tail, xs = pack fs ++ tail ∧ (tail = [] ∨ Truncated tail) := by
  by_cases empty : xs = []
  · exact ⟨[], xs, rfl, Or.inl empty⟩
  rcases first_record empty with bad | ⟨f, rest, eq⟩
  · exact ⟨[], xs, rfl, Or.inr bad⟩
  have shorter : rest.length < xs.length := by
    rw [eq, List.length_append, Signed.wire_length]; omega
  obtain ⟨fs, tail, h, ok⟩ := decompose rest
  exact ⟨f :: fs, tail, by rw [eq, h, pack_cons, List.append_assoc], ok⟩
termination_by xs.length

end CVPBase.Encoding
