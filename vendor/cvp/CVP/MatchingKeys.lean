module

public import CVP.FineRoot
public import CVP.RootMatch

public section

open scoped Classical

namespace CVP.MatchingKeys

/-- If `l.map f` has no duplicates, then `f` is injective on the members of `l`. -/
theorem inj_of_nodup_map {α κ : Type*} (f : α → κ) :
    ∀ (l : List α), (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _, x, hx, _, _, _ => by simp at hx
  | a :: t, h, x, hx, y, hy, hxy => by
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨hn, ht⟩ := h
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd (List.mem_map.2 ⟨y, hy, hxy.symm⟩) hn
    · exact absurd (List.mem_map.2 ⟨x, hx, hxy⟩) hn
    · exact inj_of_nodup_map f t ht x hx y hy hxy

theorem kept_nodup {α β κ : Type*}
    (xs : List α) (ys : List β) (k : α → κ) (l : β → κ) (good : α → β → Prop) [∀ a b, Decidable (good a b)]
    (hk : (xs.map k).Nodup) (hl : (ys.map l).Nodup)
    (hmatch : ∀ a b a' b', good a b → good a' b' → (k a = k a' ↔ l b = l b')) :
    let kept := (xs.product ys).filter (fun p => decide (good p.1 p.2))
    (kept.map (fun p => k p.1)).Nodup ∧ (kept.map (fun p => l p.2)).Nodup := by
  intro kept
  -- A filtered product of lists without duplicates has no duplicates.
  have hxs : xs.Nodup := List.Nodup.of_map k hk
  have hys : ys.Nodup := List.Nodup.of_map l hl
  have hkept : kept.Nodup := List.Nodup.filter _ (List.Nodup.product hxs hys)
  -- membership in `kept`
  have mem : ∀ p ∈ kept, p.1 ∈ xs ∧ p.2 ∈ ys ∧ good p.1 p.2 := by
    rintro ⟨a, b⟩ hp
    have h := List.mem_filter.1 hp
    exact ⟨(List.mem_product.1 h.1).1, (List.mem_product.1 h.1).2,
      of_decide_eq_true h.2⟩
  refine ⟨List.Nodup.map_on ?_ hkept, List.Nodup.map_on ?_ hkept⟩
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq (h : k a = k a')
    obtain ⟨ha, hb, hg⟩ := mem _ hp
    obtain ⟨ha', hb', hg'⟩ := mem _ hq
    have h2 : l b = l b' := (hmatch a b a' b' hg hg').1 h
    have e1 : a = a' := inj_of_nodup_map k xs hk a ha a' ha' h
    have e2 : b = b' := inj_of_nodup_map l ys hl b hb b' hb' h2
    rw [e1, e2]
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq (h : l b = l b')
    obtain ⟨ha, hb, hg⟩ := mem _ hp
    obtain ⟨ha', hb', hg'⟩ := mem _ hq
    have h1 : k a = k a' := (hmatch a b a' b' hg hg').2 h
    have e1 : a = a' := inj_of_nodup_map k xs hk a ha a' ha' h1
    have e2 : b = b' := inj_of_nodup_map l ys hl b hb b' hb' h
    rw [e1, e2]

end CVP.MatchingKeys
