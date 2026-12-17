module

public import CVP.IntegerTree
public import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Pairwise

public section

namespace CVP.AveragingTree

variable {α β σ κ ν : Type*} [DecidableEq σ]

-- In the general case nodup is required only for the mapped occurrence keys.
theorem pairwise_supports_of_keys
    (E : List (α × β))
    (left : α → Finset σ) (right : β → Finset σ)
    (k : α → κ) (l : β → ν)
    (nL : (E.map (fun p => k p.1)).Nodup)
    (nR : (E.map (fun p => l p.2)).Nodup)
    (hL : ∀ p ∈ E, ∀ q ∈ E, p.1 ≠ q.1 →
      Disjoint (left p.1) (left q.1))
    (hR : ∀ p ∈ E, ∀ q ∈ E, p.2 ≠ q.2 →
      Disjoint (right p.2) (right q.2))
    (hLR : ∀ p ∈ E, ∀ q ∈ E,
      Disjoint (left p.1) (right q.2)) :
    (E.map (fun p => left p.1 ∪ right p.2)).Pairwise Disjoint := by
  induction E with
  | nil => simp
  | cons p E ih =>
    rw [List.map_cons, List.nodup_cons] at nL nR
    rw [List.map_cons, List.pairwise_cons]
    have hp : p ∈ p :: E := by simp
    have up : ∀ {q}, q ∈ E → q ∈ p :: E :=
      fun h => List.mem_cons.mpr (Or.inr h)
    constructor
    · intro s hs
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
      have hq' := up hq
      have neL : p.1 ≠ q.1 := by
        intro he
        exact nL.1 (List.mem_map.mpr ⟨q, hq, congrArg k he.symm⟩)
      have neR : p.2 ≠ q.2 := by
        intro he
        exact nR.1 (List.mem_map.mpr ⟨q, hq, congrArg l he.symm⟩)
      apply Finset.disjoint_union_left.mpr
      constructor
      · exact Finset.disjoint_union_right.mpr
          ⟨hL p hp q hq' neL, hLR p hp q hq'⟩
      · exact Finset.disjoint_union_right.mpr
          ⟨(hLR q hq' p hp).symm, hR p hp q hq' neR⟩
    · exact ih nL.2 nR.2
        (fun a ha b hb => hL a (up ha) b (up hb))
        (fun a ha b hb => hR a (up ha) b (up hb))
        (fun a ha b hb => hLR a (up ha) b (up hb))

-- Ordinary occurrence nodup is the identity-key specialization.
theorem pairwise_supports
    (E : List (α × β))
    (left : α → Finset σ) (right : β → Finset σ)
    (nL : (E.map Prod.fst).Nodup)
    (nR : (E.map Prod.snd).Nodup)
    (hL : ∀ p ∈ E, ∀ q ∈ E, p.1 ≠ q.1 →
      Disjoint (left p.1) (left q.1))
    (hR : ∀ p ∈ E, ∀ q ∈ E, p.2 ≠ q.2 →
      Disjoint (right p.2) (right q.2))
    (hLR : ∀ p ∈ E, ∀ q ∈ E,
      Disjoint (left p.1) (right q.2)) :
    (E.map (fun p => left p.1 ∪ right p.2)).Pairwise Disjoint := by
  exact pairwise_supports_of_keys E left right id id nL nR hL hR hLR

-- The size identity applies to both versions.
theorem support_card_add
    (E : List (α × β))
    (left : α → Finset σ) (right : β → Finset σ)
    (hLR : ∀ p ∈ E, ∀ q ∈ E,
      Disjoint (left p.1) (right q.2)) :
    ∀ p ∈ E,
      (left p.1).card + (right p.2).card =
        (left p.1 ∪ right p.2).card := by
  intro p hp
  exact (Finset.card_union_of_disjoint (hLR p hp p hp)).symm

end CVP.AveragingTree
