import ExactCVP.ReleaseWinnerOrder
import ExactCVP.ReleaseCleanListIds

/-!
# Simple array winners agree exactly with the parity buckets

With keys that identify exactly the parity classes, the pairs produced by
`Winners.pairs` (last index, earliest minimum-score index) coincide, in order,
with `CleanList.selectIds`, and gathering the winners yields
`NearTable.representatives`.
-/

namespace CVPRelease.WinnerClient

variable {m n : ℕ}

/-- Integer score of a row: the cleared squared distance key. -/
def score (A : Spec.Basis m n) (t : Fin m → ℚ) (xs : List (Spec.Coeff n))
    (i : Fin xs.length) : ℤ :=
  CVPBase.Distance.key A t (xs.get i)

theorem score_le (A : Spec.Basis m n) (t : Fin m → ℚ) (xs : List (Spec.Coeff n))
    (a b : Fin xs.length) :
    score A t xs a ≤ score A t xs b ↔
      CVPBase.Distance.squared A t (xs.get a) ≤ CVPBase.Distance.squared A t (xs.get b) :=
  CVPBase.Distance.key_le_iff A t _ _

theorem score_eq (A : Spec.Basis m n) (t : Fin m → ℚ) (xs : List (Spec.Coeff n))
    (a b : Fin xs.length) :
    score A t xs a = score A t xs b ↔
      CVPBase.Distance.squared A t (xs.get a) = CVPBase.Distance.squared A t (xs.get b) := by
  rw [le_antisymm_iff, le_antisymm_iff, score_le, score_le]

theorem readRow_get (xs : List (Spec.Coeff n)) (a : Fin xs.length) :
    CleanList.readRow xs a.val = xs.get a := by
  simp [CleanList.readRow, Tiny.lookup_eq]

/-- Two lists strictly ascending in the first coordinate with the same members are equal. -/
theorem eq_of_strict : ∀ {l₁ l₂ : List (ℕ × ℕ)},
    l₁.Pairwise (fun a b => a.1 < b.1) → l₂.Pairwise (fun a b => a.1 < b.1) →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by simpa using (h b).2 (by simp)
  | a :: _, [], _, _, h => by simpa using (h a).1 (by simp)
  | a :: l, b :: l', h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      rcases List.mem_cons.1 ((h a).1 (by simp)) with e | ha
      · exact e
      rcases List.mem_cons.1 ((h b).2 (by simp)) with e | hb
      · exact e.symm
      have := h₁.1 b hb
      have := h₂.1 a ha
      omega
    subst hab
    congr 1
    apply eq_of_strict h₁.2 h₂.2
    intro x
    constructor
    · intro hx
      rcases List.mem_cons.1 ((h x).1 (List.mem_cons_of_mem _ hx)) with rfl | hx'
      · exact absurd (h₁.1 _ hx) (lt_irrefl _)
      · exact hx'
    · intro hx
      rcases List.mem_cons.1 ((h x).2 (List.mem_cons_of_mem _ hx)) with rfl | hx'
      · exact absurd (h₂.1 _ hx) (lt_irrefl _)
      · exact hx'

section
variable (A : Spec.Basis m n) (t : Fin m → ℚ) (xs : List (Spec.Coeff n))
  (key : Fin xs.length → ℕ)
  (SAME : ∀ i j, key i = key j ↔
    CVP.NearTable.parity (xs.get i) = CVP.NearTable.parity (xs.get j))
include SAME

/-- Every selected ID pair is realized by an array winner pair. -/
theorem mem_of_select {i j : ℕ} (h : (i, j) ∈ CleanList.selectIds A t xs) :
    ∃ a b : Fin xs.length, (a, b) ∈ Winners.pairs key (score A t xs) ∧ a.val = i ∧ b.val = j := by
  obtain ⟨x, y, hx, hy, hxy, hall⟩ := CleanList.selectIds_spec A t h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hy
  refine ⟨⟨i, hi⟩, ⟨j, hj⟩, (WinnerOrder.mem_iff key _).2 ⟨(SAME _ _).2 ?_, ?_⟩, rfl, rfl⟩
  · simpa using hxy
  · intro k hk
    have hk' := (SAME _ _).1 hk
    obtain ⟨h1, h2, h3⟩ := hall k.val (xs.get k) (by simp) (by simpa using hk')
    refine ⟨Fin.le_iff_val_le_val.mpr h1, (score_le A t xs _ _).2 (by simpa using h2), ?_⟩
    intro e
    exact Fin.le_iff_val_le_val.mpr (h3 (by simpa using (score_eq A t xs _ _).1 e))

/-- Exact agreement, in order, of the array winner pairs and the selected ID pairs. -/
theorem pairs_eq :
    (Winners.pairs key (score A t xs)).map (fun p => (p.1.val, p.2.val)) =
      CleanList.selectIds A t xs := by
  apply eq_of_strict
  · exact List.pairwise_map.2 ((WinnerOrder.ordered key (score A t xs)).imp fun h => h)
  · exact CleanList.selectIds_ordered A t xs
  · rintro ⟨i, j⟩
    constructor
    · intro h
      obtain ⟨⟨a, b⟩, hab, e⟩ := List.mem_map.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      have hmem : CVP.NearTable.parity (xs.get a) ∈
          (CleanList.selectIds A t xs).map
            (fun ij => CVP.NearTable.parity (CleanList.readRow xs ij.1)) := by
        rw [CleanList.selectIds_keys, TableRows.distinct_eq, List.mem_dedup]
        exact List.mem_map.2 ⟨_, by simp, rfl⟩
      obtain ⟨⟨i', j'⟩, hS, hpar⟩ := List.mem_map.1 hmem
      obtain ⟨a', b', hab', rfl, rfl⟩ := mem_of_select A t xs key SAME hS
      rw [readRow_get] at hpar
      have hk : key a = key a' := (SAME _ _).2 hpar.symm
      obtain ⟨rfl, rfl⟩ := WinnerOrder.unique key _ hab hab' hk
      exact hS
    · intro h
      obtain ⟨a, b, hab, rfl, rfl⟩ := mem_of_select A t xs key SAME h
      exact List.mem_map.2 ⟨(a, b), hab, rfl⟩

/-- Gathering the array winners yields exactly the nearest representatives. -/
theorem gather_eq :
    (Winners.ids key (score A t xs)).map xs.get = CVP.NearTable.representatives A t xs := by
  rw [← CleanList.gather_eq, CleanList.gather, ← pairs_eq A t xs key SAME, Winners.ids,
    List.map_map, List.map_map]
  apply List.map_congr_left
  intro p _
  exact (readRow_get xs p.2).symm

end

#print axioms pairs_eq
#print axioms gather_eq

end CVPRelease.WinnerClient
