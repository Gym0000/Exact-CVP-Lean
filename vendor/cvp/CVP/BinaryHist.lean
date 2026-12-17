module

public import CVP.SlotRecords
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

@[expose] public section

namespace CVP.BinaryHist

/-! ## Recursive types -/

def Leaf (M N : ℕ) : ℕ → Type
  | 0 => Fin N
  | d + 1 => Fin M × Bool × Leaf M N d

def Hist (M N : ℕ) : ℕ → Type
  | 0 => Fin N
  | d + 1 => Fin M × Hist M N d × Hist M N d

/-! ## Instances

Recurse on the depth explicitly, so typeclass search never needs to
unfold a recursive type at an unknown depth.
-/

instance leafDecidableEq (M N : ℕ) :
    (d : ℕ) → DecidableEq (Leaf M N d)
  | 0 => inferInstanceAs (DecidableEq (Fin N))
  | d + 1 =>
    letI : DecidableEq (Leaf M N d) := leafDecidableEq M N d
    inferInstanceAs (DecidableEq (Fin M × Bool × Leaf M N d))

instance leafFintype (M N : ℕ) :
    (d : ℕ) → Fintype (Leaf M N d)
  | 0 => inferInstanceAs (Fintype (Fin N))
  | d + 1 =>
    letI : Fintype (Leaf M N d) := leafFintype M N d
    inferInstanceAs (Fintype (Fin M × Bool × Leaf M N d))

instance histDecidableEq (M N : ℕ) :
    (d : ℕ) → DecidableEq (Hist M N d)
  | 0 => inferInstanceAs (DecidableEq (Fin N))
  | d + 1 =>
    letI : DecidableEq (Hist M N d) := histDecidableEq M N d
    inferInstanceAs (DecidableEq (Fin M × Hist M N d × Hist M N d))

instance histFintype (M N : ℕ) :
    (d : ℕ) → Fintype (Hist M N d)
  | 0 => inferInstanceAs (Fintype (Fin N))
  | d + 1 =>
    letI : Fintype (Hist M N d) := histFintype M N d
    inferInstanceAs (Fintype (Fin M × Hist M N d × Hist M N d))

/-! ## Generic tagging and disjointness lemmas

These lemmas are independent of the recursive types.
A tag records both the group and the side of a pairing.
-/

section Tags

variable {M : ℕ} {α : Type}

/-- Attach a group and a side to a slot. -/
def tag (g : Fin M) (b : Bool) : α ↪ (Fin M × Bool × α) where
  toFun i := (g, b, i)
  inj' := by
    intro i j h
    exact congrArg (fun x : Fin M × Bool × α => x.2.2) h

/-- Distinct tags give disjoint images, regardless of the source sets. -/
theorem tag_disjoint
    (g g' : Fin M) (b b' : Bool)
    (s t : Finset α)
    (hne : (g, b) ≠ (g', b')) :
    Disjoint (s.map (tag g b)) (t.map (tag g' b')) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hy
  apply hne
  exact congrArg
    (fun z : Fin M × Bool × α => (z.1, z.2.1))
    (hi.trans hj.symm)

/-- Left and right slots are always disjoint. -/
theorem left_right_disjoint
    (g : Fin M) (s t : Finset α) :
    Disjoint (s.map (tag g false)) (t.map (tag g true)) := by
  apply tag_disjoint
  simp

/-- Different groups give disjoint images, even across different sides. -/
theorem different_tags_disjoint
    {g g' : Fin M} (hne : g ≠ g')
    (b b' : Bool) (s t : Finset α) :
    Disjoint (s.map (tag g b)) (t.map (tag g' b')) := by
  apply tag_disjoint
  intro h
  exact hne (congrArg Prod.fst h)

variable [DecidableEq α]

/-- Combine two sets of slots under one pairing group. -/
def fork (g : Fin M) (s t : Finset α) :
    Finset (Fin M × Bool × α) :=
  s.map (tag g false) ∪ t.map (tag g true)

/-- The two tagged images contribute their full cardinalities. -/
theorem card_fork (g : Fin M) (s t : Finset α) :
    (fork g s t).card = s.card + t.card := by
  unfold fork
  rw [Finset.card_union_of_disjoint (left_right_disjoint g s t),
      Finset.card_map, Finset.card_map]

/-- Every slot in a fork has the specified outer group. -/
theorem mem_fork_group
    {g : Fin M} {s t : Finset α} {x : Fin M × Bool × α}
    (hx : x ∈ fork g s t) :
    x.1 = g := by
  rcases Finset.mem_union.mp hx with hl | hr
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hl
    rfl
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hr
    rfl

/-- Entire forks belonging to different groups never overlap. -/
theorem different_groups_disjoint
    {g g' : Fin M} (hne : g ≠ g')
    (s t u v : Finset α) :
    Disjoint (fork g s t) (fork g' u v) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hne ((mem_fork_group hx).symm.trans (mem_fork_group hy))

end Tags

/-! ## Underlying slots -/

/-- The underlying slots of a pairing history. -/
def slots (M N : ℕ) :
    (d : ℕ) → Hist M N d → Finset (Leaf M N d)
  | 0, i => {i}
  | d + 1, h =>
    let p : Fin M × Hist M N d × Hist M N d := h
    fork p.1
      (slots M N d p.2.1)
      (slots M N d p.2.2)

section Histories

variable {M N d : ℕ}

/-- The depth-zero history occupies exactly its given slot. -/
@[simp]
theorem slots_zero (i : Fin N) :
    slots M N 0 i = ({i} : Finset (Fin N)) := by
  rfl

/-- The defining successor equation, with the union made explicit. -/
theorem slots_succ (g : Fin M) (l r : Hist M N d) :
    slots M N (d + 1) (g, l, r) =
      (slots M N d l).map (tag g false) ∪
      (slots M N d r).map (tag g true) := by
  rfl

/-- The left and right children of any pairing occupy disjoint slots. -/
theorem slots_left_right_disjoint
    (g : Fin M) (l r : Hist M N d) :
    Disjoint
      ((slots M N d l).map (tag g false))
      ((slots M N d r).map (tag g true)) := by
  exact left_right_disjoint g _ _

/-- Histories with distinct outer groups have disjoint underlying slots. -/
theorem slots_different_groups_disjoint
    {g g' : Fin M} (hne : g ≠ g')
    (l r l' r' : Hist M N d) :
    Disjoint
      (slots M N (d + 1) (g, l, r))
      (slots M N (d + 1) (g', l', r')) := by
  exact different_groups_disjoint hne
    (slots M N d l) (slots M N d r)
    (slots M N d l') (slots M N d r')

/-- Main structural lemma: every depth-d history occupies exactly 2^d slots.

The base case is a singleton. At each successor step, tagging preserves
cardinality and makes the two child images disjoint, so their cardinalities
add: 2^d + 2^d = 2^(d+1).
-/
theorem card_slots (M N d : ℕ) (h : Hist M N d) :
    (slots M N d h).card = 2 ^ d := by
  induction d with
  | zero =>
    change ({h} : Finset (Fin N)).card = 2 ^ 0
    exact Finset.card_singleton _
  | succ d ih =>
    let p : Fin M × Hist M N d × Hist M N d := h
    change
      (fork p.1
        (slots M N d p.2.1)
        (slots M N d p.2.2)).card = 2 ^ (d + 1)
    rw [card_fork, ih p.2.1, ih p.2.2, pow_succ, Nat.mul_two]

end Histories

/-! ## Cardinality of the ambient leaf type -/

/-- There are exactly (2*M)^d * N possible leaves.

At depth zero there are N choices. Each additional level independently
chooses one of M groups and one of two sides.
-/
theorem card_leaf (M N d : ℕ) :
    Fintype.card (Leaf M N d) = (2 * M) ^ d * N := by
  induction d with
  | zero =>
    change Fintype.card (Fin N) = (2 * M) ^ 0 * N
    simp
  | succ d ih =>
    change
      Fintype.card (Fin M × Bool × Leaf M N d) =
        (2 * M) ^ (d + 1) * N
    rw [Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool, ih, pow_succ]
    ring

/-!
No positivity or nonemptiness assumptions on M or N are required.
In particular, when a history type is empty, the universally quantified
card_slots theorem holds vacuously.
-/

end CVP.BinaryHist
