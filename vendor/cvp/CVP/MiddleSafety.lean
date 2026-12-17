module

public import CVP.RootExecution

@[expose] public section
namespace CVP.PairStream
open Slot
variable {α κ : Type*}

def Slot.Good (Q : α → Prop) : Slot α → Prop
  | vacant         => True
  | waitingLeft x  => Q x
  | waitingRight y => Q y
  | closed         => True

def Valid (P : κ → α → Prop) (s : κ → Slot α) : Prop :=
  ∀ i, Slot.Good (P i) (s i)

-- The local invariant: all eight constructor combinations.
theorem middle_good
    (Q : α → Prop) (t : Slot α) (a : α ⊕ α)
    (ht : Slot.Good Q t)
    (ha : Q (Sum.elim id id a)) :
    let z := middle t a
    Slot.Good Q z.1 ∧
      ∀ p ∈ z.2.toList, Q p.1 ∧ Q p.2 := by
  cases t <;> cases a <;>
    simp_all [middle, Slot.Good, Sum.elim]

variable [DecidableEq κ]

-- Updating the state preserves validity and yields valid output pairs.
theorem middle_valid
    (P : κ → α → Prop) (s : κ → Slot α)
    (k : κ) (a : α ⊕ α)
    (hs : Valid P s)
    (ha : P k (Sum.elim id id a)) :
    let z := middle (s k) a
    Valid P (Function.update s k z.1) ∧
      ∀ p ∈ z.2.toList, P k p.1 ∧ P k p.2 := by
  intro z
  obtain ⟨hstate, hout⟩ :=
    middle_good (P k) (s k) a (hs k) ha
  refine ⟨?_, hout⟩
  intro i
  by_cases hi : i = k
  · subst i
    rw [Function.update_self]
    exact hstate
  · rw [Function.update_of_ne hi]
    exact hs i

-- Tagging outputs preserves validity, including the identity of the key.
theorem middle_valid_tagged
    (P : κ → α → Prop) (s : κ → Slot α)
    (k : κ) (a : α ⊕ α)
    (hs : Valid P s)
    (ha : P k (Sum.elim id id a)) :
    let z := middle (s k) a
    Valid P (Function.update s k z.1) ∧
      ∀ t ∈ z.2.toList.map (Prod.mk k),
        t.1 = k ∧ P t.1 t.2.1 ∧ P t.1 t.2.2 := by
  intro z
  obtain ⟨hstate, hout⟩ := middle_valid P s k a hs ha
  refine ⟨hstate, ?_⟩
  intro t ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  exact ⟨rfl, hout p hp⟩

end CVP.PairStream
