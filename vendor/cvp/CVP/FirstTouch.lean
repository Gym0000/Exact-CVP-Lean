module

public import CVP.FirstBuckets

public section
namespace CVP.FirstTouch
open PairMoments
variable {α κ : Type*} [DecidableEq κ] (key : α → κ)

theorem mem_firsts_cons {a b : α} {xs : List α} :
    b ∈ firsts key (a :: xs) ↔ b = a ∨ (b ∈ firsts key xs ∧ key b ≠ key a) := by
  simp [firsts, List.mem_filter]

/-- A record with no earlier competitor is retained. -/
theorem mem_firsts_of_no_earlier (left right : List α) (y : α) :
    (∀ z ∈ left, key z ≠ key y) → y ∈ firsts key (left ++ y :: right) := by
  induction left with
  | nil =>
    intro _
    show y ∈ firsts key (y :: right)
    exact (mem_firsts_cons key).mpr (Or.inl rfl)
  | cons z left ih =>
    intro h
    show y ∈ firsts key (z :: (left ++ y :: right))
    exact (mem_firsts_cons key).mpr (Or.inr
      ⟨ih (fun w hw => h w (List.mem_cons.mpr (Or.inr hw))),
       fun e => h z (List.mem_cons.mpr (Or.inl rfl)) e.symm⟩)

/-- A missing value has an earlier retained competitor of the same key. -/
theorem exists_first_touch (xs : List α) (y : α) :
    y ∈ xs → y ∉ firsts key xs →
    ∃ left a right, xs = left ++ a :: right ∧ key a = key y ∧ y ∈ right ∧
      a ∈ firsts key xs ∧ ∀ z ∈ left, key z ≠ key y := by
  induction xs with
  | nil => intro hy; cases hy
  | cons x xs ih =>
    intro hy hn
    have hhead : x ∈ firsts key (x :: xs) := (mem_firsts_cons key).mpr (Or.inl rfl)
    have hy' : y ∈ xs := by
      rcases List.mem_cons.mp hy with e | h
      · exact (hn (by rw [e]; exact hhead)).elim
      · exact h
    by_cases hk : key x = key y
    · exact ⟨[], x, xs, rfl, hk, hy', hhead, fun z hz => by cases hz⟩
    · have hn' : y ∉ firsts key xs := fun hm =>
        hn ((mem_firsts_cons key).mpr (Or.inr ⟨hm, fun e => hk e.symm⟩))
      obtain ⟨left, a, right, he, hka, hyr, ha, hl⟩ := ih hy' hn'
      refine ⟨x :: left, a, right, congrArg (List.cons x) he, hka, hyr, ?_, ?_⟩
      · exact (mem_firsts_cons key).mpr
          (Or.inr ⟨ha, fun e => hk (e.symm.trans hka)⟩)
      · intro z hz
        rcases List.mem_cons.mp hz with e | hz
        · rw [e]; exact hk
        · exact hl z hz

end CVP.FirstTouch
