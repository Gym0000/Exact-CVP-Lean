import ExactCVP.ReleaseWireInteger

/-!
# Rational fields and rectangular arrays

A fraction always occupies two integer fields. Each row contributes exactly
the column count to the list of rationals, including when that count is zero.
-/

namespace CVPRelease.Wire

open Spec

variable {m n : ℕ} {α : Type}

theorem fractions_cons (q : ℚ) (qs : List ℚ) :
    fractions (q :: qs) = q.num :: (q.den : ℤ) :: fractions qs := rfl

theorem fractions_length (qs : List ℚ) : (fractions qs).length = 2 * qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => rw [fractions_cons, List.length_cons, List.length_cons, ih,
      List.length_cons, Nat.mul_succ]

/-- Equality of both canonical fields forces equality of the rationals in order. -/
theorem fractions_injective : Function.Injective fractions := by
  intro qs
  induction qs with
  | nil =>
    intro rs h
    cases rs with
    | nil => rfl
    | cons r rs => cases h
  | cons q qs ih =>
    intro rs h
    cases rs with
    | nil => cases h
    | cons r rs =>
      rw [fractions_cons, fractions_cons] at h
      obtain ⟨num, rest⟩ := List.cons.inj h
      obtain ⟨den, tail⟩ := List.cons.inj rest
      exact congrArg₂ List.cons (Rat.ext num (Int.ofNat_inj.mp den)) (ih tail)

theorem rows_succ (A : Fin (m + 1) → Fin n → α) :
    rows A = List.ofFn (A 0) ++ rows (fun i : Fin m => A i.succ) := by
  unfold rows
  rw [List.ofFn_succ, List.flatten_cons]

theorem rows_length (A : Fin m → Fin n → α) : (rows A).length = m * n := by
  induction m with
  | zero => simp [rows]
  | succ m ih =>
    rw [rows_succ, List.length_append, List.length_ofFn, ih, Nat.succ_mul, Nat.add_comm]

/-- Membership in the flattened list is exactly occurrence at some pair of indices. -/
theorem mem_rows {A : Fin m → Fin n → α} {x : α} :
    x ∈ rows A ↔ ∃ i j, A i j = x := by
  simp [rows, List.mem_flatten]

/-- At fixed shape, flattening in row order is injective for any entry type. -/
theorem rows_injective : Function.Injective (rows (m := m) (n := n) (α := α)) := by
  induction m with
  | zero =>
    intro A B _
    exact funext fun i => Fin.elim0 i
  | succ m ih =>
    intro A B h
    rw [rows_succ, rows_succ] at h
    obtain ⟨head, tail⟩ := List.append_inj h (by rw [List.length_ofFn, List.length_ofFn])
    funext i
    exact Fin.cases (List.ofFn_injective head) (fun j => congrFun (ih tail) j) i

theorem basisFields_length (B : Basis m n) :
    (basisFields B).length = 2 + 2 * (m * n) := by
  rw [basisFields, List.length_append, fractions_length, rows_length B]
  rfl

/-- The signed dimension header survives even when the array has no entries. -/
theorem basisFields_injective : Function.Injective (basisFields (m := m) (n := n)) := by
  intro B C h
  have data : fractions (rows B) = fractions (rows C) := (List.cons.inj (List.cons.inj h).2).2
  exact rows_injective (fractions_injective data)

end CVPRelease.Wire
