/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.Host

/-!
# Sparse memory bound for a placed score table

The cost depends on the bit length of the base address, not its numeric
value. Packing is a mathematical description of the input layout.
-/

@[expose] public section

namespace CVPBase.Selection.Program
open CVPMachine.Algorithm

/-- Only two metadata cells and the contiguous score array can contribute to sparse input
space. -/
theorem pack_support (b : ℕ) (ys : List ℤ) :
    (pack b ys).support ⊆ insert 8 (insert 9 (Finset.Ico b (b + ys.length))) := by
  intro a ha
  by_contra bad
  simp only [Finset.mem_insert, Finset.mem_Ico, not_or] at bad
  apply Finsupp.mem_support_iff.mp ha
  simp only [pack, Finsupp.update_apply, bad.1, bad.2.1, ↓reduceIte, Finset.sum_apply']
  refine Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne ?_
  have := i.isLt
  omega

/-- The input uses at most `N+2` nonzero words, even for a large base address. -/
theorem space_pack (b : ℕ) (hb : 12 ≤ b) (x : ℤ) (xs : List ℤ) {v : ℕ}
    (scores : ∀ y ∈ x :: xs, bits y ≤ v) :
    space (pack b (x :: xs)) ≤ (xs.length + 3) * (2 * widthBound 3 b xs.length v + 1) := by
  classical
  let m := pack b (x :: xs)
  let w := widthBound 3 b xs.length v
  let slots := insert 8 (insert 9 (Finset.Ico b (b + (x :: xs).length)))
  have endSize : (b + xs.length).size ≤ w := le_max_of_le_right (le_max_left ..)
  have table : Table m b x xs := table_pack b hb x xs
  have card : slots.card ≤ xs.length + 3 := by
    have h := Finset.card_insert_le 8 (insert 9 (Finset.Ico b (b + (x :: xs).length)))
    have g := Finset.card_insert_le 9 (Finset.Ico b (b + (x :: xs).length))
    rw [Nat.card_Ico] at g
    simp only [List.length_cons] at g h
    dsimp only [slots, List.length_cons]
    omega
  have cell (a : ℕ) (ha : a ∈ slots) : addressBits a + bits (m a) + 1 ≤ 2 * w + 1 := by
    simp only [slots, Finset.mem_insert, Finset.mem_Ico, List.length_cons] at ha
    have ha' : addressBits a ≤ w :=
      (Nat.size_le_size (by omega : a ≤ b + xs.length)).trans endSize
    have value : bits (m a) ≤ w := by
      rcases ha with rfl | rfl | ⟨h₁, h₂⟩
      · rw [table.count]
        exact (Nat.size_le_size (by omega : xs.length + 1 ≤ b + xs.length)).trans endSize
      · rw [table.base]
        exact (Nat.size_le_size (by omega : b ≤ b + xs.length)).trans endSize
      · have hi : a-b < (x::xs).length := by simp only [List.length_cons]; omega
        have eq := table.scores (a-b) _ (List.getElem?_eq_getElem hi)
        rw [Nat.add_sub_of_le h₁] at eq
        rw [eq]
        exact le_max_of_le_left (scores _ (List.getElem_mem hi))
    omega
  change m.support.sum (fun a => addressBits a + bits (m a) + 1) ≤ _
  calc
    _ ≤ ∑ a ∈ slots, (addressBits a + bits (m a) + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (pack_support b (x :: xs)) (by intros; omega)
    _ ≤ ∑ _a ∈ slots, (2 * w + 1) := Finset.sum_le_sum cell
    _ = slots.card * (2 * w + 1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ card

end CVPBase.Selection.Program
