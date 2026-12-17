module

public import CVP.BinaryHist
public import CVP.TreeInventory
import Mathlib.Data.List.OfFn

@[expose] public section
namespace CVP.BinaryHist

namespace Leaf

/-- Separate the outermost digit from the remaining leaf. -/
def unroot (M N d : ℕ) :
    Leaf M N (d + 1) ≃ ((Fin M × Bool) × Leaf M N d) where
  toFun x := ((x.1, x.2.1), x.2.2)
  invFun x := (x.1.1, x.1.2, x.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Prepend one coordinate, leaving the final component unchanged. -/
def prependEquiv (A B : Type) (d : ℕ) :
    (A × (Fin d → A) × B) ≃ ((Fin (d + 1) → A) × B) where
  toFun x :=
    (Fin.cases (motive := fun _ => A) x.1 x.2.1, x.2.2)
  invFun x := (x.1 0, (fun i => x.1 i.succ), x.2)
  left_inv := by
    rintro ⟨a, f, b⟩
    rfl
  right_inv := by
    rintro ⟨f, b⟩
    apply Prod.ext
    · funext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        rfl
    · rfl

/-- An empty coordinate family, together with its final component. -/
def emptyEquiv (A B : Type) :
    B ≃ ((Fin 0 → A) × B) where
  toFun b := (Fin.elim0, b)
  invFun x := x.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨f, b⟩
    apply Prod.ext
    · funext i
      exact Fin.elim0 i
    · rfl

/-- The digits in root-to-leaf order, together with the final slot. -/
def digitsEquiv (M N : ℕ) :
    (d : ℕ) → Leaf M N d ≃ ((Fin d → Fin M × Bool) × Fin N)
  | 0 => emptyEquiv (Fin M × Bool) (Fin N)
  | d + 1 =>
      (unroot M N d).trans
        ((Equiv.prodCongr (Equiv.refl (Fin M × Bool))
          (digitsEquiv M N d)).trans
            (prependEquiv (Fin M × Bool) (Fin N) d))

variable {M N d : ℕ}

-- The outermost digit is coordinate zero.
@[simp]
theorem digitsEquiv_zero (x : Leaf M N (d + 1)) :
    (digitsEquiv M N (d + 1) x).1 0 = (x.1, x.2.1) := by
  rfl

-- Successor coordinates are precisely the recursive coordinates.
@[simp]
theorem digitsEquiv_succ (x : Leaf M N (d + 1)) (i : Fin d) :
    (digitsEquiv M N (d + 1) x).1 i.succ =
      (digitsEquiv M N d x.2.2).1 i := by
  rfl

-- The final slot is unchanged at depth zero.
@[simp]
theorem digitsEquiv_slot_zero (x : Leaf M N 0) :
    (digitsEquiv M N 0 x).2 = x := by
  rfl

-- Removing the outermost digit does not change the final slot.
@[simp]
theorem digitsEquiv_slot_succ (x : Leaf M N (d + 1)) :
    (digitsEquiv M N (d + 1) x).2 =
      (digitsEquiv M N d x.2.2).2 := by
  rfl

/-- The final slot, defined independently by recursion. -/
def slot (M N : ℕ) : (d : ℕ) → Leaf M N d → Fin N
  | 0 => fun x => x
  | d + 1 => fun x => slot M N d x.2.2

theorem digitsEquiv_slot (x : Leaf M N d) :
    (digitsEquiv M N d x).2 = slot M N d x := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih x.2.2

/-- Convert a finite coordinate family to a list of exactly that length. -/
def ofFnEquiv (A : Type) (d : ℕ) :
    (Fin d → A) ≃ {xs : List A // xs.length = d} where
  toFun f := ⟨List.ofFn f, by simp⟩
  invFun xs i :=
    xs.val[i.val]'(by rw [xs.property]; exact i.isLt)
  left_inv := by
    intro f
    funext i
    simp
  right_inv := by
    rintro ⟨xs, h⟩
    apply Subtype.ext
    apply List.ext_getElem
    · simp [h]
    · intro i hi hj
      simp

/-- Reversal is an involution on lists of a fixed length. -/
def reverseEquiv (A : Type) (d : ℕ) :
    {xs : List A // xs.length = d} ≃
      {xs : List A // xs.length = d} where
  toFun xs := ⟨xs.val.reverse, by simp [xs.property]⟩
  invFun xs := ⟨xs.val.reverse, by simp [xs.property]⟩
  left_inv xs := Subtype.ext (List.reverse_reverse xs.val)
  right_inv xs := Subtype.ext (List.reverse_reverse xs.val)

/-- Convert coordinates to a fixed-length list in reverse index order. -/
def reversedOfFnEquiv (A : Type) (d : ℕ) :
    (Fin d → A) ≃ {xs : List A // xs.length = d} :=
  (ofFnEquiv A d).trans (reverseEquiv A d)

@[simp]
theorem reversedOfFnEquiv_apply {A : Type} (f : Fin d → A) :
    (reversedOfFnEquiv A d f).val = (List.ofFn f).reverse := by
  rfl

/-- Keep the root separate, reverse the remaining digits, and keep the slot. -/
def reversedDigitsEquiv (M N d : ℕ) :
    Leaf M N (d + 1) ≃
      ((Fin M × Bool) ×
        {ds : List (Fin M × Bool) // ds.length = d} × Fin N) :=
  (unroot M N d).trans
    (Equiv.prodCongr (Equiv.refl (Fin M × Bool))
      ((digitsEquiv M N d).trans
        (Equiv.prodCongr
          (reversedOfFnEquiv (Fin M × Bool) d)
          (Equiv.refl (Fin N)))))

-- The root remains separate and unchanged.
@[simp]
theorem reversedDigitsEquiv_root (x : Leaf M N (d + 1)) :
    (reversedDigitsEquiv M N d x).1 = (x.1, x.2.1) := by
  rfl

-- Exactly the non-root digits occur, in leaf-to-root order.
@[simp]
theorem reversedDigitsEquiv_list (x : Leaf M N (d + 1)) :
    (reversedDigitsEquiv M N d x).2.1.val =
      (List.ofFn (fun i : Fin d =>
        (digitsEquiv M N (d + 1) x).1 i.succ)).reverse := by
  rfl

-- The final slot is preserved by the reversed-list representation.
@[simp]
theorem reversedDigitsEquiv_slot (x : Leaf M N (d + 1)) :
    (reversedDigitsEquiv M N d x).2.2 =
      slot M N (d + 1) x := by
  exact digitsEquiv_slot (M := M) (N := N) (d := d) x.2.2

end Leaf

def slotRecord {α : Type*} {M N d : ℕ}
    (val : Leaf M N (d+1) → α) (i : Leaf M N (d+1)) : PairStream.Record M α :=
  let code := Leaf.reversedDigitsEquiv M N d i
  ⟨code.1,code.2.1.val,val i⟩

theorem slot_depth {α : Type*} {M N d : ℕ}
    (val : Leaf M N (d+1) → α) (i : Leaf M N (d+1)) :
    (slotRecord val i).inner.length = d :=
  (Leaf.reversedDigitsEquiv M N d i).2.1.property

theorem budget_slots (n m d J : ℕ) :
    Fintype.card (Leaf (4^J) (2^(m-d+Parameters.padding n)) J) = Parameters.slots n m d J :=
  card_leaf ..

end CVP.BinaryHist
