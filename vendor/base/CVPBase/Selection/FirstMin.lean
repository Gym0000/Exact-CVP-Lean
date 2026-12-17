/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.Basic

/-!
# First minimum of a nonempty stream

Keep the position as well as the score. This distinguishes repeated entries
and permits a caller to retrieve the winning record from a separate table.
Indices start at zero. No sentinel, default element or distinctness is needed.
-/

@[expose] public section

namespace CVPBase.Selection

variable {β : Type*} [LinearOrder β]

/-- Strict improvement only. A tie preserves the incumbent. -/
def update (p : ℕ × β) (i : ℕ) (x : β) : ℕ × β :=
  if x < p.2 then (i, x) else p

/-- Resume at position `i` with an existing incumbent `p`. -/
def scan (p : ℕ × β) (i : ℕ) : List β → ℕ × β
  | [] => p
  | x :: xs => scan (update p i x) (i + 1) xs

/-- First minimizing index and its value in `x :: xs`. -/
def firstMin (x : β) (xs : List β) : ℕ × β := scan (0, x) 1 xs

/-- Scores have priority, with earlier positions breaking ties. -/
def Beats (r p : ℕ × β) : Prop := r.2 ≤ p.2 ∧ (r.2 = p.2 → r.1 ≤ p.1)

/-- Priority by score and then by position is transitive. -/
theorem Beats.trans {a b c : ℕ × β} (hab : Beats a b) (hbc : Beats b c) :
    Beats a c := by
  refine ⟨hab.1.trans hbc.1, fun he => ?_⟩
  have h := le_antisymm hab.1 (hbc.1.trans_eq he.symm)
  exact Nat.le_trans (hab.2 h) (hbc.2 (h.symm.trans he))

/-- An update is at least as good as both inputs when the incumbent occurs first. -/
theorem update_beats (p : ℕ × β) (i : ℕ) (x : β) (hi : p.1 ≤ i) :
    Beats (update p i x) p ∧ Beats (update p i x) (i, x) := by
  unfold update
  split
  · next h => exact ⟨⟨h.le, fun e => (h.ne e).elim⟩, le_rfl, fun _ => Nat.le_refl _⟩
  · next h => exact ⟨⟨le_rfl, fun _ => Nat.le_refl _⟩, le_of_not_gt h, fun _ => hi⟩

/-- The winning occurrence is either the incumbent or a specific offset into the unread
suffix. -/
theorem scan_mem (p : ℕ × β) (i : ℕ) (xs : List β) :
    let r := scan p i xs
    r = p ∨ ∃ j, xs[j]? = some r.2 ∧ r.1 = i + j := by
  induction xs generalizing p i with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    dsimp only [scan]
    rcases ih (update p i x) (i + 1) with h | ⟨j, hj, he⟩
    · rw [h]
      unfold update
      split
      · exact .inr ⟨0, rfl, rfl⟩
      · exact .inl rfl
    · exact .inr ⟨j + 1, hj, he.trans (by omega)⟩

/-- The final pair beats the incumbent and every occurrence in the suffix. -/
theorem scan_beats (p : ℕ × β) (i : ℕ) (xs : List β) (hi : p.1 ≤ i) :
    let r := scan p i xs
    Beats r p ∧ ∀ j y, xs[j]? = some y → Beats r (i + j, y) := by
  induction xs generalizing p i with
  | nil => exact ⟨⟨le_rfl, fun _ => Nat.le_refl _⟩, by simp⟩
  | cons x xs ih =>
    dsimp only [scan]
    have hu : (update p i x).1 ≤ i + 1 := by unfold update; split <;> omega
    obtain ⟨a, b⟩ := ih (update p i x) (i + 1) hu
    obtain ⟨c, d⟩ := update_beats p i x hi
    refine ⟨a.trans c, ?_⟩
    rintro (_ | j) y h
    · have e : x = y := Option.some.inj h
      subst y
      exact a.trans d
    · rw [show i + j.succ = i + 1 + j by omega]
      exact b j y h

/-- The index is in range and no earlier occurrence ties or improves its score. -/
theorem firstMin_spec (x : β) (xs : List β) :
    let r := firstMin x xs
    (x :: xs)[r.1]? = some r.2 ∧
      ∀ j y, (x :: xs)[j]? = some y → Beats r (j, y) := by
  unfold firstMin
  dsimp only
  constructor
  · rcases scan_mem (0, x) 1 xs with h | ⟨j, hj, he⟩
    · rw [h]; rfl
    · rw [he, Nat.add_comm 1 j]
      exact hj
  · obtain ⟨a, b⟩ := scan_beats (0, x) 1 xs (Nat.zero_le 1)
    rintro (_ | j) y h
    · have e : x = y := Option.some.inj h
      subst y
      exact a
    · rw [show j + 1 = 1 + j by omega]
      exact b j y h

/-- A caller can process batches without revisiting the original prefix. -/
theorem scan_append (p : ℕ × β) (i : ℕ) (xs ys : List β) :
    scan p i (xs ++ ys) = scan (scan p i xs) (i + xs.length) ys := by
  induction xs generalizing p i with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, scan, List.length_cons, ih]
    rw [show i + 1 + xs.length = i + (xs.length + 1) by omega]

end CVPBase.Selection
