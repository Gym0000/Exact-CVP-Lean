import ExactCVP.ReleaseWeightsNormalize

/-!
# Counting independent fair bits

A tape is the full iterated function type. The number of complete tapes,
the factorization of arbitrary products over bit coordinates, and the
head/tail averaging rule all follow from finite sums on that type.
-/

namespace CVPRelease.Weights

open Finset

variable {m r k : ℕ}

/-- Exactly one equally weighted outcome for every complete bit string. -/
theorem card_tape (m r : ℕ) :
    Fintype.card (Tape m r) = 2 ^ (Nat.clog 2 m * r) := by
  simp [Tape, pow_mul]

theorem mean_prod_fin {α : Type*} [Fintype α] (g : Fin r → α → ℝ) :
    mean (fun x : Fin r → α => ∏ i, g i (x i)) = ∏ i, mean (g i) := by
  unfold mean
  rw [← Fintype.prod_sum, Fintype.card_fun, Fintype.card_fin, prod_div_distrib]
  simp

/-- The joint law factors over every bit of every attempt. -/
theorem fair_bits (g : Fin r → Fin (Nat.clog 2 m) → Bool → ℝ) :
    mean (fun x : Tape m r => ∏ i, ∏ j, g i j (x i j)) =
      ∏ i, ∏ j, (g i j false + g i j true) / 2 := by
  rw [mean_prod_fin (fun i (y : Fin (Nat.clog 2 m) → Bool) => ∏ j, g i j (y j))]
  apply prod_congr rfl
  intro i _
  rw [mean_prod_fin (g i)]
  simp [mean, add_comm]

/-- Separate a first block, retaining the uniform law on *all* remaining blocks. -/
theorem mean_cons {α : Type*} [Fintype α] (f : (Fin (r + 1) → α) → ℝ) :
    mean f = mean (fun x : α => mean (fun xs : Fin r → α => f (Fin.cons x xs))) := by
  let e := Fin.consEquiv (fun _ : Fin (r + 1) => α)
  unfold mean
  rw [← e.sum_comp f, ← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type, ← sum_div, div_div, mul_comm]
  rfl

theorem word_lt (x : Fin k → Bool) : word x < 2 ^ k := by
  induction k with
  | zero => simp [word]
  | succ k ih =>
    have h := ih (fun i => x i.succ)
    rw [word, pow_succ]
    split <;> omega

theorem word_injective (k : ℕ) : Function.Injective (@word k) := by
  induction k with
  | zero => exact fun x y _ => funext fun i => Fin.elim0 i
  | succ k ih =>
    intro x y h
    have hx := word_lt (fun i : Fin k => x i.succ)
    have hy := word_lt (fun i : Fin k => y i.succ)
    rw [word, word] at h
    have pair : x 0 = y 0 ∧ word (fun i => x i.succ) = word (fun i => y i.succ) := by
      cases ex : x 0 <;> cases ey : y 0 <;> simp [ex, ey] at h ⊢ <;> omega
    funext i
    cases i using Fin.cases with
    | zero => exact pair.1
    | succ i => exact congrFun (ih pair.2) i

/-- The executable word is a bijection even in width zero. -/
theorem word_bijective (k : ℕ) :
    Function.Bijective (fun x : Fin k → Bool => (⟨word x, word_lt x⟩ : Fin (2 ^ k))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨fun _ _ h => word_injective k (congrArg Fin.val h), by simp⟩

theorem sum_word (g : Fin (2 ^ k) → ℝ) :
    ∑ x : Fin k → Bool, g ⟨word x, word_lt x⟩ = ∑ i, g i :=
  (Equiv.ofBijective _ (word_bijective k)).sum_comp g

/-- Split a uniform range into an accepted prefix and a constant continuation.
Subtracting the continuation lets the rejected summands vanish. -/
theorem sum_cut {d : ℕ} (hmd : m ≤ d) (f : Fin m → ℝ) (c : ℝ) :
    (∑ i : Fin d, if h : i.val < m then f ⟨i.val, h⟩ else c) =
      (∑ i, f i) + ((d : ℝ) - m) * c := by
  let g (i : Fin d) := if h : i.val < m then f ⟨i.val, h⟩ else c
  have hsum : ∑ j : Fin m, (f j - c) = ∑ i : Fin d, (g i - c) := by
    calc
      _ = ∑ i : Fin d with i.val < m, (g i - c) := by
        refine sum_bij (fun j _ => Fin.castLE hmd j) ?_ ?_ ?_ ?_
        · intro j _
          exact mem_filter.mpr ⟨mem_univ _, j.isLt⟩
        · intro j _ l _ h
          exact Fin.ext (congrArg (@Fin.val d) h)
        · intro i hi
          exact ⟨⟨i.val, (mem_filter.mp hi).2⟩, mem_univ _, rfl⟩
        · intro j _
          simp [g, j.isLt]
      _ = _ := by
        apply sum_subset (filter_subset _ _)
        intro i _ hi
        have hn : ¬i.val < m := fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
        simp [g, hn]
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  change (∑ i, g i) = _
  linarith

/-- One-block rejection probability at the minimum bit width. -/
noncomputable def reject (m : ℕ) : ℝ := 1 - m / (2 : ℝ) ^ Nat.clog 2 m

theorem mean_block (hm : 0 < m) (f : Fin m → ℝ) (c : ℝ) :
    mean (fun x : Fin (Nat.clog 2 m) → Bool =>
      if h : word x < m then f ⟨word x, h⟩ else c) =
      (1 - reject m) * mean f + reject m * c := by
  let g (i : Fin (2 ^ Nat.clog 2 m)) := if h : i.val < m then f ⟨i.val, h⟩ else c
  have hs := sum_word g
  unfold g at hs
  dsimp only at hs
  rw [sum_cut (Nat.le_pow_clog (by decide : 1 < 2) m)] at hs
  rw [mean, hs, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mean, Fintype.card_fin]
  unfold reject
  push_cast
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  field_simp
  ring

theorem block_size_lt (hm : 0 < m) : 2 ^ Nat.clog 2 m < 2 * m := by
  by_cases hone : m = 1
  · subst m
    have hc : Nat.clog 2 1 ≤ 0 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by simp)
    rw [Nat.eq_zero_of_le_zero hc]
    decide
  have h : 1 < m := by omega
  have hc := Nat.clog_pos (by decide : 1 < 2) h
  calc
    _ = 2 ^ ((Nat.clog 2 m).pred + 1) :=
      congrArg (fun n : ℕ => 2 ^ n) (Nat.succ_pred_eq_of_pos hc).symm
    _ = 2 ^ (Nat.clog 2 m).pred * 2 := pow_succ _ _
    _ < 2 * m := by have := Nat.pow_pred_clog_lt_self 2 h; omega

theorem reject_mem (hm : 0 < m) : reject m ∈ Set.Ico (0 : ℝ) (1 / 2) := by
  have hlow : (m : ℝ) ≤ 2 ^ Nat.clog 2 m := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m
  have hhigh : (2 : ℝ) ^ Nat.clog 2 m < 2 * m := by exact_mod_cast block_size_lt hm
  have hd : (0 : ℝ) < 2 ^ Nat.clog 2 m := by positivity
  refine ⟨sub_nonneg.mpr ((div_le_one hd).mpr hlow), ?_⟩
  have hh : (1 : ℝ) / 2 < m / (2 : ℝ) ^ Nat.clog 2 m :=
    (lt_div_iff₀ hd).mpr (by linarith)
  unfold reject
  linarith

theorem reject_pow_le (hm : 0 < m) (r : ℕ) : reject m ^ r ≤ (1 / 2 : ℝ) ^ r :=
  pow_le_pow_left₀ (reject_mem hm).1 (reject_mem hm).2.le r

end CVPRelease.Weights
