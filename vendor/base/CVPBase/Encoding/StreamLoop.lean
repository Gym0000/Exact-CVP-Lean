/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Encoding.StreamExit

/-!
# Parsing consecutive records in a single execution

The induction is over complete fields. It allows an incomplete final field
and arbitrary old contents of the destination. The write bound grows by
one cell per committed integer.
-/

@[expose] public section

namespace CVPBase.IntegerStream
open CVPMachine.Algorithm CVPBase.RAM CVPBase.Encoding

/-- Consecutive signed integers in memory, preserving occurrence order. -/
def Stored (dst : ℕ) (zs : List ℤ) (m : Memory) : Prop :=
  ∀ j z, zs[j]? = some z → m (dst + j) = z

/-- Add an integer before an already stored suffix. -/
theorem Stored.cons {dst : ℕ} {zs : List ℤ} {m : Memory} {z : ℤ}
    (tail : Stored (dst + 1) zs m) (head : m dst = z) : Stored dst (z :: zs) m := by
  intro j x hx
  cases j with
  | zero => exact head.trans (Option.some.inj hx)
  | succ j =>
    rw [show dst + (j + 1) = dst + 1 + j by omega]
    exact tail j x hx

variable {P : Program} {e stop w dst a : ℕ} {m : Memory}
  {fs : List Signed} {xs : List Bool}

/-- At most thirteen instructions per input bit, plus a final exit.
The destination may abut the first readable source cell. -/
theorem loop (h : Placed P e stop w) (s : Stable stop dst m) (ptr : m 1 = ↑a)
    (lo : 30 ≤ dst) (gap : dst + fs.length ≤ a)
    (endPos : a + (pack fs ++ xs).length = stop) (input : Slice m a (pack fs ++ xs))
    (small : ∀ f ∈ fs, f.digits.length ≤ w) (endKind : xs = [] ∨ Truncated xs) :
    ∃ r n, n ≤ 13 * (pack fs ++ xs).length + 7 ∧
      Path P (dst + fs.length) (rate w) (e + 3) m (e + 46) r n ∧
      Exit stop (dst + fs.length) xs r ∧ Stored dst (fs.map Signed.integer) r ∧
      ∀ j, 12 ≤ j → j < dst → r j = m j := by
  induction fs generalizing a dst m with
  | nil =>
    obtain ⟨r, n, bound, path, done⟩ := finish h s lo gap ptr endPos input endKind
    exact ⟨r, n, bound, path.widen (by simp; omega), done, by simp [Stored],
      fun _ low _ => path.frame low⟩
  | cons f fs ih =>
    rw [pack_cons, List.append_assoc] at input endPos ⊢
    rw [List.length_append] at endPos
    rw [List.length_cons] at gap
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp small
    obtain ⟨u, first, state, next, val, keep⟩ :=
      step h s ptr (by omega) (by omega) (by omega) head input
    have rest := (input.keep first (by omega)).drop
    obtain ⟨r, n, bound, more, done, table, kept⟩ :=
      ih state next (by omega) (by omega) (by omega) rest tail
    rw [List.length_cons, show dst + (fs.length + 1) = dst + 1 + fs.length by omega]
    have full := (first.widen (Nat.le_add_right _ fs.length)).seq more
    refine ⟨r, _, ?_, full, done, table.cons ((kept _ (by omega) (by omega)).trans val), ?_⟩
    · rw [List.length_append, Signed.wire_length]
      omega
    · intro j low high
      exact (kept j low (by omega)).trans (keep j low high)

end CVPBase.IntegerStream
