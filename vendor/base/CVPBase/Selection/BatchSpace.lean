/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.BatchCost

/-!
# Initial memory of a compact candidate batch

Separate the time result, which allows arbitrary old contents, from
the footprint calculation. The latter counts a clean initial image,
including each address and all live arguments before the scan starts.
-/

@[expose] public section

namespace CVPBase.Selection.Batch

open CVPMachine.Algorithm CVPBase.Distance

/-- The first unused address after the registers, scores, matrix, target
and coefficient vectors, respectively. -/
def extent (m n N : ℕ) := 30 + N + m * n + m + N * n

/-- A clean image has no unrelated live cells or unbounded old scores.
Only the eight argument registers precede the input arrays. -/
structure Clean (mem : Memory) (m n N : ℕ) : Prop where
  /-- No scratch values, cursor or preloaded scores. -/
  initial : ∀ i, i < 30 + N → i ∉ [18, 19, 20, 21, 22, 23, 26, 27] → mem i = 0
  /-- No unrelated live cells beyond the candidate array. -/
  outside : ∀ i, extent m n N ≤ i → mem i = 0

/-- At most one word per address. The extra term n in the bit length
covers the column count in the header even if both arrays are empty. -/
def inputSpace (m n N g v : ℕ) :=
  extent m n N * (2 * (extent m n N + n).size + g + v + 1)

private theorem array_cell {a r c : ℕ} (lo : a ≤ r) (hi : r < a + c)
    {m n : ℕ} (size : c = m * n) :
    ∃ i : Fin m, ∃ j : Fin n, a + i.val * n + j.val = r := by
  subst c
  have pos : 0 < n := by
    by_contra! h
    have hzero : n = 0 := by omega
    rw [hzero, Nat.mul_zero] at hi
    omega
  refine ⟨⟨(r - a) / n, (Nat.div_lt_iff_lt_mul pos).mpr (by omega)⟩,
    ⟨(r - a) % n, Nat.mod_lt _ pos⟩, ?_⟩
  dsimp only
  rw [Nat.mul_comm ((r - a) / n), Nat.add_assoc, Nat.div_add_mod, Nat.add_sub_of_le lo]

variable {m n g v : ℕ} {mem : Memory} {A : Fin m → Fin n → ℤ} {u : Fin m → ℤ}
  {zs : List (Fin n → ℤ)}

private theorem header_cell {N i : ℕ} (h : Header mem (compact m n N) m n 30 N)
    (clean : Clean mem m n N) (hi : i < 30 + N) :
    bits (mem i) ≤ (extent m n N + n).size := by
  by_cases hc : i ∈ [18, 19, 20, 21, 22, 23, 26, 27]
  · have width (a : ℕ) (ha : a ≤ extent m n N + n) :
        bits (↑a) ≤ (extent m n N + n).size := Nat.size_le_size ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [h.rows, h.cols, h.matrix, h.target, h.coeff, h.stride, h.table, h.length]
      apply width
      simp only [compact, extent]
      omega
  · rw [clean.initial i hi hc]
    exact Nat.zero_le _

/-- For a clean compact image, no width hypothesis on arbitrary background
memory is needed. Each occupied address lies in a known data region. -/
theorem space_le (h : Header mem (compact m n zs.length) m n 30 zs.length)
    (d : Data mem (compact m n zs.length) (30 + zs.length) A u zs)
    (clean : Clean mem m n zs.length)
    (ha : ∀ i j, bits (A i j) ≤ g) (hu : ∀ i, bits (u i) ≤ g)
    (hz : ∀ z ∈ zs, ∀ j, bits (z j) ≤ v) :
    space mem ≤ inputSpace m n zs.length g v := by
  let E := extent m n zs.length
  have support : mem.support ⊆ Finset.range E := by
    intro a hmem
    apply Finset.mem_range.mpr
    exact lt_of_not_ge (fun bad => Finsupp.mem_support_iff.mp hmem (clean.outside a bad))
  have cell (a : ℕ) (ha' : a ∈ Finset.range E) :
      addressBits a + bits (mem a) + 1 ≤ 2 * (E + n).size + g + v + 1 := by
    have hi := Finset.mem_range.mp ha'
    have addr : addressBits a ≤ (E + n).size := Nat.size_le_size (by omega)
    by_cases first : a < 30 + zs.length
    · have val : bits (mem a) ≤ (E + n).size := header_cell h clean first
      omega
    by_cases second : a < 30 + zs.length + m * n
    · obtain ⟨i, j, rfl⟩ := array_cell (Nat.le_of_not_lt first) second (m := m) (n := n) rfl
      rw [show mem (30 + zs.length + i.val * n + j.val) = A i j from d.matrix i j]
      have := ha i j
      omega
    by_cases third : a < 30 + zs.length + m * n + m
    · let i : Fin m := ⟨a - (30 + zs.length + m * n), by omega⟩
      have value : mem a = u i := by
        have r := d.target i
        simp only [compact, i, Nat.add_sub_of_le (Nat.le_of_not_lt second)] at r
        exact r
      rw [value]
      have := hu i
      omega
    obtain ⟨i, j, rfl⟩ :=
      array_cell (Nat.le_of_not_lt third) hi (m := zs.length) (n := n) rfl
    have get := List.getElem?_eq_getElem i.isLt
    rw [show mem (30 + zs.length + m * n + m + i.val * n + j.val) = zs[i.val] j from
      d.coeff i.val _ get j]
    have := hz _ (List.getElem_mem i.isLt) j
    omega
  change mem.support.sum (fun a => addressBits a + bits (mem a) + 1) ≤ _
  calc
    _ ≤ ∑ a ∈ Finset.range E, (addressBits a + bits (mem a) + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg support (by intros; omega)
    _ ≤ ∑ _a ∈ Finset.range E, (2 * (E + n).size + g + v + 1) := Finset.sum_le_sum cell
    _ = _ := by simp [inputSpace, E]

end CVPBase.Selection.Batch
