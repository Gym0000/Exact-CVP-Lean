module

public import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

@[expose] public section
namespace CVP.RootMatch

variable {G : Type*} [AddCommGroup G]

def Cong (k : ℕ) (a b : G) : Prop :=
  ∃ z : G, a - b = k • z

variable {a b m a' b' m' x : G}

theorem cong4_complement
    (hab : a + b = m + m) (hm : Cong 2 m x) :
    Cong 4 b (x + x - a) := by
  obtain ⟨z, hz⟩ := hm
  refine ⟨z, ?_⟩
  calc
    b - (x + x - a) = (a + b) - (x + x) := by abel
    _ = (m - x) + (m - x) := by rw [hab]; abel
    _ = 4 • z := by rw [hz]; abel

theorem cong4_match_right
    (hab : a + b = m + m) (hm : Cong 2 m x)
    (hab' : a' + b' = m' + m') (hm' : Cong 2 m' x)
    (ha : Cong 4 a a') :
    Cong 4 b b' := by
  obtain ⟨u, hu⟩ := cong4_complement hab hm
  obtain ⟨v, hv⟩ := cong4_complement hab' hm'
  obtain ⟨w, hw⟩ := ha
  refine ⟨u - v - w, ?_⟩
  calc
    b - b' = (b - (x + x - a)) - (b' - (x + x - a'))
        - (a - a') := by abel
    _ = 4 • (u - v - w) := by
      rw [hu, hv, hw]
      abel

theorem cong4_match_left
    (hab : a + b = m + m) (hm : Cong 2 m x)
    (hab' : a' + b' = m' + m') (hm' : Cong 2 m' x)
    (hb : Cong 4 b b') :
    Cong 4 a a' := by
  exact cong4_match_right
    ((add_comm b a).trans hab) hm
    ((add_comm b' a').trans hab') hm' hb

theorem cong4_imp_cong2 (h : Cong 4 a a') :
    Cong 2 a a' := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z + z, hz.trans (by abel)⟩

theorem coordinate_keys_injective
    {I : Type*} (l r : I → G) (x : G)
    (success : ∀ i, ∃ m, l i + r i = m + m ∧ Cong 2 m x)
    (sep : ∀ i j, Cong 4 (l i) (l j) →
                  Cong 4 (r i) (r j) → i = j) :
    (∀ i j, Cong 4 (l i) (l j) → i = j) ∧
    (∀ i j, Cong 4 (r i) (r j) → i = j) := by
  constructor
  · intro i j hl
    obtain ⟨m, hi, hm⟩ := success i
    obtain ⟨m', hj, hm'⟩ := success j
    exact sep i j hl (cong4_match_right hi hm hj hm' hl)
  · intro i j hr
    obtain ⟨m, hi, hm⟩ := success i
    obtain ⟨m', hj, hm'⟩ := success j
    exact sep i j (cong4_match_left hi hm hj hm' hr) hr

end CVP.RootMatch
