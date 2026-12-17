/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Encoding.StreamPrefix

/-!
# From a length prefix to a signed value

The prefix count is computed in the same run as the magnitude and sign.
Only control registers and scratch space are changed before the store.
-/

@[expose] public section

namespace CVPBase.IntegerStream
open CVPMachine.Algorithm CVPBase.RAM CVPBase.Encoding

variable {P : Program} {e stop w dst a : ℕ} {m : Memory}
  {f : Signed} {xs : List Bool}

/-- A run of ones is read from its actual positions in the input. -/
theorem Slice.ones {k : ℕ} (input : Slice m a (List.replicate k true ++ xs)) :
    ∀ j < k, m (a + j) = 2 := by
  intro j hj
  have hj' : j < (List.replicate k true).length := by simpa
  rw [input j (by simp; omega), List.getElem_append_left hj']
  simp

/-- Accumulating a magnitude and applying its sign stays within the number of digits. -/
theorem integer_width (f : Signed) : bits f.integer ≤ f.digits.length := by
  let add := fun (x : ℤ) (b : Bool) => 2 * x + if b then 1 else 0
  have aux (ds : List Bool) (z : ℤ) : bits (ds.foldl add z) ≤ bits z + ds.length := by
    induction ds generalizing z with
    | nil => simp
    | cons b ds ih =>
      have step : bits (add z b) ≤ bits z + 1 := by
        apply Nat.size_le.mpr
        rw [pow_succ]
        have h : z.natAbs < 2 ^ bits z := Nat.lt_size_self _
        unfold add
        split <;> omega
      rw [List.foldl_cons, List.length_cons]
      exact (ih _).trans (by omega)
  have bound : bits (f.digits.foldl add 0) ≤ f.digits.length := by
    simpa only [show bits 0 = 0 by rfl, Nat.zero_add] using aux f.digits 0
  change bits (if f.neg then -(f.digits.foldl add 0) else f.digits.foldl add 0) ≤ _
  split
  · simpa only [bits, CVPMachine.RAM.bits, Int.natAbs_neg] using bound
  · exact bound

/-- Execute the prefix and digit loops for the first complete field in a
longer stream. The returned cursor points to the suffix. -/
theorem field (h : Placed P e stop w) (s : Stable stop dst m) (ptr : m 1 = ↑a)
    (lo : 12 ≤ a) (room : a + f.wire.length ≤ stop) (small : f.digits.length ≤ w)
    (input : Slice m a (f.wire ++ xs)) :
    ∃ r, Path P 12 (rate w) (e + 6) m (e + 38) r (19 * f.digits.length + 21) ∧
      Stable stop dst r ∧ r 0 = f.integer ∧ r 1 = ↑(a + f.wire.length) := by
  let k := f.digits.length
  have len : f.wire.length = 2 * k + 2 := f.wire_length
  have raw : Slice m a (List.replicate k true ++ false :: (f.digits ++ f.neg :: xs)) := by
    simpa only [Signed.wire, List.append_assoc, List.cons_append, List.nil_append] using input
  obtain ⟨u, pre, inv⟩ := ones h s ptr lo k (by omega) raw.ones
  have after : Slice m (a + k) (false :: (f.digits ++ f.neg :: xs)) := by
    simpa only [List.length_replicate] using raw.drop
  have tag : u (a + k) = 1 := (pre.frame (by omega)).trans (after 0 (by simp))
  obtain ⟨v, delim, ready⟩ := delimiter h inv (by omega) (by omega) tag
  have payload : Slice m (a + k + 1) (f.digits ++ f.neg :: xs) := Slice.drop (xs := [false]) after
  have seen := (payload.keep (pre.seq delim) (by omega)).field
  have place : Structured.At P (e + 19) (SignedField.code (e + 19)) := h.text.right.left
  obtain ⟨r, read, val, next⟩ := SignedField.path_run place (by omega) ready.ptr ready.count seen
  have price : SignedProgram.rate (SignedField.width (e + 19) (a + k + 1) k) ≤ rate w := by
    have : (e + 19 + 19).size ≤ w := h.target (by decide : 38 ≤ 46)
    have := h.size (by omega : a + k + 1 + k ≤ stop)
    unfold SignedProgram.rate SignedField.width rate
    unfold k at *
    omega
  have cursor : r 1 = ↑(a + f.wire.length) := by
    rw [next, len]
    unfold k; congr 1; omega
  rw [show 19 * f.digits.length + 21 = 1 + 10 * k + 9 + SignedField.steps k by
    unfold SignedField.steps k; omega]
  exact ⟨r, (pre.seq delim).seq ((read.mono_rate price).widen (by decide)),
    ready.toStable.keep read, val, cursor⟩

end CVPBase.IntegerStream
