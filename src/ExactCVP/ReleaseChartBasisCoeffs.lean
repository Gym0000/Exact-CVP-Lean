import ExactCVP.ReleaseChart
import ExactCVP.ReleaseShear
import ExactCVP.ReleaseShortRank

/-!
# Integer coefficients at a fixed cut

The two blocks keep the original column order. The flat vector has length
`n`, so its use as input to a basis map requires no transport of that map.
-/

namespace CVPRelease.ChartBasis

variable {n k : ℕ}

-- Keep the proofs in the executable index operations axiom-free.
private theorem restore (hk : k ≤ n) : k + (n - k) = n := by
  induction k generalizing n with
  | zero => exact Nat.zero_add n
  | succ k ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hk)
    | succ n =>
      rw [Nat.succ_sub_succ_eq_sub, Nat.succ_add, ih (Nat.le_of_succ_le_succ hk)]

private theorem offset_lt {a : ℕ} (ha : k ≤ a) (han : a < n) : a - k < n - k := by
  refine Nat.lt_of_add_lt_add_left (show k + (a - k) < k + (n - k) from ?_)
  rw [restore ha, restore (Nat.le_trans ha (Nat.le_of_lt han))]
  exact han

/-- The original index of a column numbered from zero in the suffix. -/
def suffixIndex (hk : k ≤ n) (j : Fin (n-k)) : Fin n :=
  ⟨k + j.val, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left j.isLt k) (restore hk)⟩

/-- Read the first `k` entries. -/
def prefixCoeffs (hk : k ≤ n) (x : Fin n → ℤ) (i : Fin k) : ℤ := x (i.castLE hk)

/-- Read the entries starting at `k`. -/
def suffixCoeffs (hk : k ≤ n) (x : Fin n → ℤ) (j : Fin (n-k)) : ℤ := x (suffixIndex hk j)

/-- Concatenate two integer blocks in column order. -/
def concat (n : ℕ) (z : Fin k → ℤ) (u : Fin (n-k) → ℤ) (i : Fin n) : ℤ :=
  if h : i.val < k then z ⟨i.val, h⟩
  else u ⟨i.val - k, offset_lt (Nat.le_of_not_lt h) i.isLt⟩

variable (hk : k ≤ n) (z w : Fin k → ℤ) (u v : Fin (n-k) → ℤ)

theorem concat_of_lt (i : Fin n) (hi : i.val < k) :
    concat n z u i = z ⟨i.val, hi⟩ := dite_eq_left hi

theorem concat_of_le (i : Fin n) (hi : k ≤ i.val) :
    concat n z u i = u ⟨i.val - k, Nat.sub_lt_sub_right hi i.isLt⟩ :=
  dite_eq_right (Nat.not_lt.mpr hi)

@[simp] theorem concat_castLE (i : Fin k) :
    concat n z u (i.castLE hk) = z i :=
  concat_of_lt z u _ i.isLt

@[simp] theorem concat_suffixIndex (j : Fin (n-k)) :
    concat n z u (suffixIndex hk j) = u j := by
  rw [concat_of_le z u _ (Nat.le_add_right k j.val)]
  exact congrArg u (Fin.ext (Nat.add_sub_cancel_left k j.val))

@[simp] theorem prefixCoeffs_concat :
    prefixCoeffs hk (concat n z u) = z :=
  funext (concat_castLE hk z u)

@[simp] theorem suffixCoeffs_concat :
    suffixCoeffs hk (concat n z u) = u :=
  funext (concat_suffixIndex hk z u)

@[simp] theorem concat_prefix_suffix (x : Fin n → ℤ) :
    concat n (prefixCoeffs hk x) (suffixCoeffs hk x) = x := by
  funext i
  rcases lt_or_ge i.val k with hi | hi
  · rw [concat_of_lt _ _ i hi]
    rfl
  · rw [concat_of_le _ _ i hi]
    exact congrArg x (Fin.ext (Nat.add_sub_of_le hi))

theorem suffixCoeffs_eq_zero_iff (x : Fin n → ℤ) :
    suffixCoeffs hk x = 0 ↔ ∀ i : Fin n, k ≤ i.val → x i = 0 := by
  constructor
  · intro h i hi
    have he := congrFun (concat_prefix_suffix hk x) i
    rw [concat_of_le _ _ i hi, h] at he
    exact he.symm
  · exact fun h => funext fun j => h (suffixIndex hk j) (Nat.le_add_right k j.val)

theorem prefixCoeffs_eq_zero_iff (x : Fin n → ℤ) :
    prefixCoeffs hk x = 0 ↔ ∀ i : Fin n, i.val < k → x i = 0 := by
  constructor
  · exact fun h i hi => congrFun h ⟨i.val, hi⟩
  · exact fun h => funext fun i => h (i.castLE hk) i.isLt

theorem concat_add :
    concat n (z + w) (u + v) = concat n z u + concat n w v := by
  funext i
  simp only [concat, Pi.add_apply]
  split <;> rfl

@[simp] theorem concat_zero_zero (n k : ℕ) :
    concat n (0 : Fin k → ℤ) 0 = 0 := by
  funext i
  unfold concat
  split <;> rfl

theorem concat_blocks :
    concat n 0 u + concat n z 0 = concat n z u := by
  rw [← concat_add, zero_add, add_zero]

theorem concat_single_prefix (i : Fin k) :
    concat n (Pi.single i 1) 0 = Pi.single (i.castLE hk) 1 := by
  funext l
  rcases lt_or_ge l.val k with hl | hl
  · rw [concat_of_lt _ _ l hl]
    simp [Pi.single_apply, Fin.ext_iff]
  · have hne : l ≠ i.castLE hk := by
      intro h
      subst l
      exact i.isLt.not_ge hl
    rw [concat_of_le _ _ l hl, Pi.single_eq_of_ne hne]
    rfl

theorem concat_single_suffix (j : Fin (n-k)) :
    concat n (0 : Fin k → ℤ) (Pi.single j 1) = Pi.single (suffixIndex hk j) 1 := by
  funext l
  rcases lt_or_ge l.val k with hl | hl
  · have hne : l ≠ suffixIndex hk j := by
      intro h
      subst l
      exact hl.not_ge (Nat.le_add_right k j.val)
    rw [concat_of_lt _ _ l hl, Pi.single_eq_of_ne hne]
    rfl
  · rw [concat_of_le _ _ l hl]
    have he : l.val - k = j.val ↔ l.val = k + j.val := by omega
    simp [Pi.single_apply, Fin.ext_iff, suffixIndex, he]

end CVPRelease.ChartBasis
