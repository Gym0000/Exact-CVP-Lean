/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.FirstMin
public import Mathlib.Data.Nat.Basic

/-!
# Stable selection by a different key

A key may change the type of a score while preserving comparisons.
The index of the first minimizer is unique even when records repeat.
This module uses only linear orders and lists.
-/

@[expose] public section

namespace CVPBase.Selection

variable {α β : Type*} [LinearOrder β]

/-- An index of a minimizer with no earlier tie. -/
def FirstAt (score : α → β) (xs : List α) (i : ℕ) : Prop :=
  ∃ a, xs[i]? = some a ∧ ∀ j y, xs[j]? = some y →
    score a ≤ score y ∧ (score a = score y → i ≤ j)

/-- The table can use a different score type when it reflects weak order.
Reflection in both directions preserves the first index in a tie. -/
theorem firstAt_by_key {γ : Type*} [LinearOrder γ]
    (key : α → γ) (score : α → β)
    (faithful : ∀ a b, key a ≤ key b ↔ score a ≤ score b) (x : α) (xs : List α) :
    FirstAt score (x :: xs) (firstMin (key x) (xs.map key)).1 := by
  obtain ⟨found, best⟩ := firstMin_spec (key x) (xs.map key)
  rw [← List.map_cons, List.getElem?_map, Option.map_eq_some_iff] at found
  obtain ⟨a, ha, eq⟩ := found
  refine ⟨a, ha, ?_⟩
  intro j y hy
  have beats := best j (key y) (by rw [← List.map_cons, List.getElem?_map, hy]; rfl)
  refine ⟨(faithful a y).mp (eq.trans_le beats.1), ?_⟩
  intro he
  apply beats.2
  exact le_antisymm beats.1 (((faithful y a).mpr he.ge).trans_eq eq)

variable {score : α → β} {xs : List α} {i : ℕ}

/-- Two selections under the same scoring rule agree on the index,
including when the same record occurs more than once. -/
theorem FirstAt.unique {j : ℕ} (hi : FirstAt score xs i) (hj : FirstAt score xs j) : i = j := by
  obtain ⟨x, hx, hmin⟩ := hi
  obtain ⟨y, hy, hmin'⟩ := hj
  have hxy := hmin j y hy
  have hyx := hmin' i x hx
  have eq := le_antisymm hxy.1 hyx.1
  exact Nat.le_antisymm (hxy.2 eq) (hyx.2 eq.symm)

/-- The selected record strictly improves on every earlier record. In particular,
choosing a positive index certifies a strict improvement over the head. -/
theorem FirstAt.lt_of_lt_index {j : ℕ} {a b : α} (h : FirstAt score xs i)
    (ha : xs[i]? = some a) (hb : xs[j]? = some b) (hji : j < i) :
    score a < score b := by
  obtain ⟨x, hx, best⟩ := h
  obtain rfl := Option.some.inj (hx.symm.trans ha)
  have hxb := best j b hb
  exact lt_of_le_of_ne hxb.1 fun eq => hji.not_ge (hxb.2 eq)

/-- An order-preserving and order-reflecting encoding selects exactly the
same occurrence, even when the minimum is repeated. -/
theorem firstMin_index_eq {γ : Type*} [LinearOrder γ] (key : α → γ) (score : α → β)
    (faithful : ∀ a b, key a ≤ key b ↔ score a ≤ score b) (x : α) (tail : List α) :
    (firstMin (key x) (tail.map key)).1 = (firstMin (score x) (tail.map score)).1 :=
  (firstAt_by_key key score faithful x tail).unique
    (firstAt_by_key score score (fun _ _ => Iff.rfl) x tail)

/-- If the incumbent is the first record, it is kept exactly when there is
no strict improvement, including the case where several records tie. -/
theorem FirstAt.keeps_head {x : α} (h : FirstAt score (x :: xs) i) :
    i = 0 ↔ ∀ y ∈ xs, score x ≤ score y := by
  obtain ⟨z, hz, best⟩ := h
  constructor
  · rintro rfl y hy
    have eq : x = z := Option.some.inj hz
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hy
    exact eq.symm ▸ (best (j + 1) y hj).1
  · intro noBetter
    have hx := best 0 x rfl
    have le : score x ≤ score z := by
      rcases List.mem_cons.mp (List.mem_of_getElem? hz) with rfl | hmem
      · exact le_rfl
      · exact noBetter z hmem
    exact Nat.eq_zero_of_le_zero (hx.2 (le_antisymm hx.1 le))

/-- The returned occurrence is globally optimal iff the input contains a
global optimum. This is an exact logical equivalence, even with ties. -/
theorem FirstAt.hit_iff (h : FirstAt score xs i) :
    (∃ z, xs[i]? = some z ∧ ∀ y, score z ≤ score y) ↔
    ∃ z ∈ xs, ∀ y, score z ≤ score y := by
  obtain ⟨x, hx, best⟩ := h
  constructor
  · rintro ⟨z, hz, good⟩
    exact ⟨z, List.mem_of_getElem? hz, good⟩
  · rintro ⟨z, hz, good⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hz
    exact ⟨x, hx, fun y => (best j z hj).1.trans (good y)⟩

end CVPBase.Selection
