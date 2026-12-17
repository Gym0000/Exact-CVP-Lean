/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.BatchCost

/-!
# Finite input memory for a compact batch

The initial image consists of the eight header cells and three consecutive
arrays. The score table starts empty. This construction specifies a resident
input and makes no claim about the cost of reading or preparing it.
-/

@[expose] public section

namespace CVPBase.Selection.Batch

open CVPMachine.Algorithm

variable {m n : ℕ}

private def rowsList (A : Fin m → Fin n → ℤ) : List ℤ :=
  List.ofFn fun k : Fin (m * n) => Function.uncurry A (finProdFinEquiv.symm k)

private theorem rowsList_length (A : Fin m → Fin n → ℤ) : (rowsList A).length = m * n :=
  List.length_ofFn

private theorem rowsList_get (A : Fin m → Fin n → ℤ) (i : Fin m) (j : Fin n) :
    (rowsList A)[i.val * n + j.val]? = some (A i j) := by
  have addr : (finProdFinEquiv (i, j)).val = i.val * n + j.val := by
    rw [finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm]
  rw [← addr, rowsList, List.getElem?_ofFn]
  simp only [(finProdFinEquiv (i, j)).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  rfl

private def register (m n N i : ℕ) : ℤ :=
  if i = 18 then m else if i = 19 then n else
  if i = 20 then (compact m n N).matrix else if i = 21 then (compact m n N).target else
  if i = 22 then (compact m n N).coeff else if i = 23 then n else
  if i = 26 then 30 else if i = 27 then N else 0

private noncomputable def image (m n N : ℕ) (values : List ℤ) : Memory :=
  Finsupp.onFinset (Finset.range (30 + N + values.length))
    (fun i => if i < 30 + N then register m n N i else values[i - (30 + N)]?.getD 0) (by
      intro i hi
      rw [Finset.mem_range]
      by_contra! h
      simp [show ¬ i < 30 + N by omega,
        List.getElem?_eq_none (show values.length ≤ i - (30 + N) by omega)] at hi)

/-- Every rectangular integer matrix, target and list of candidates admits a
compact placement. Only the header and the declared input arrays may be nonzero.
This includes empty dimensions and the empty list of candidates. -/
theorem exists_placement (A : Fin m → Fin n → ℤ) (u : Fin m → ℤ) (zs : List (Fin n → ℤ)) :
    let N := zs.length
    ∃ mem, Header mem (compact m n N) m n 30 N ∧ Data mem (compact m n N) (30 + N) A u zs ∧
      (∀ i, i < 30 + N → i ∉ [18, 19, 20, 21, 22, 23, 26, 27] → mem i = 0) ∧
      (∀ i, 30 + N + m * n + m + N * n ≤ i → mem i = 0) := by
  intro N
  let values := rowsList A ++ (List.ofFn u ++ rowsList zs.get)
  let mem := image m n N values
  have low (i : ℕ) (hi : i < 30 + N) : mem i = register m n N i := by
    simp [mem, image, hi]
  have readAt (k : ℕ) : mem (30 + N + k) = values[k]?.getD 0 := by
    simp [mem, image]
  refine ⟨mem, ?_, ?_, ?_, ?_⟩
  · refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [low _ (by omega)]
    all_goals simp [register, compact]
  · refine ⟨le_rfl, Nat.le_add_right .., (Nat.le_add_right ..).trans (Nat.le_add_right ..),
      ?_, ?_, ?_⟩
    · intro i j
      have entry := rowsList_get A i j
      have inside := (List.getElem?_eq_some_iff.mp entry).choose
      change mem (30 + N + i.val * n + j.val) = _
      rw [Nat.add_assoc (30 + N), readAt]
      simp only [values, List.getElem?_append_left inside, entry, Option.getD_some]
    · intro i
      change mem (30 + N + m * n + i.val) = _
      rw [Nat.add_assoc (30 + N), readAt]
      have inside : i.val < (List.ofFn u).length := by simp
      unfold values
      rw [List.getElem?_append_right (by rw [rowsList_length]; omega), rowsList_length,
        Nat.add_sub_cancel_left, List.getElem?_append_left inside]
      simp
    · intro i z hz j
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hz
      change mem (30 + N + m * n + m + i * n + j.val) = _
      rw [show 30 + N + m * n + m + i * n + j.val =
        30 + N + (m * n + (m + (i * n + j.val))) by omega, readAt]
      unfold values
      rw [List.getElem?_append_right (by rw [rowsList_length]; omega), rowsList_length,
        Nat.add_sub_cancel_left, List.getElem?_append_right (by rw [List.length_ofFn]; omega),
        List.length_ofFn, Nat.add_sub_cancel_left, rowsList_get zs.get ⟨i, hi⟩ j]
      rfl
  · intro i hi h
    rw [low i hi]
    simp at h
    unfold register
    split_ifs <;> first | rfl | omega
  · intro i hi
    have size : values.length = m * n + (m + N * n) := by
      simp only [values, List.length_append, List.length_ofFn, rowsList_length, N]
    rw [show i = 30 + N + (i - (30 + N)) by omega, readAt,
      List.getElem?_eq_none (by omega)]
    rfl

end CVPBase.Selection.Batch
