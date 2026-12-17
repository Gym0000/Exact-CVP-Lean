import ExactCVP.ReleaseGSBlock

/-!
# A reversed integral change of coordinates

The original matrix indices are retained in `ColumnSteps`. The permutations
below convert between matrix indices and positions in the two GS orders.
-/

namespace CVPRelease.GS

open CVP.FlagBasis

variable {d : ℕ}

-- These small arithmetic proofs keep the executable permutations axiom-free.
private theorem sub_of_sum {x y n : ℕ} (h : x + y = n) : n - y = x := by
  subst n
  induction y with
  | zero => rfl
  | succ y ih => exact (Nat.succ_sub_succ_eq_sub (x + y) y).trans ih

private theorem rev_twice (i : Fin d) : i.rev.rev = i := by
  obtain ⟨k, hk⟩ := Nat.le.dest i.isLt
  change i.val.succ + k = d at hk
  have hsub := sub_of_sum ((Nat.add_comm k i.val.succ).trans hk)
  apply Fin.ext
  change d - (d - i.val.succ).succ = i.val
  rw [hsub]
  exact sub_of_sum ((Nat.succ_add i.val k).symm.trans hk)

/-- Original columns are read from last to first. -/
def oldOrder : Equiv.Perm (Fin d) := Function.Involutive.toPerm Fin.rev rev_twice

@[simp] theorem oldOrder_oldOrder (i : Fin d) : oldOrder (oldOrder i) = i :=
  rev_twice i

theorem oldOrder_val (i : Fin d) : (oldOrder i).val = d - 1 - i.val := by
  change i.rev.val = _
  rw [Fin.val_rev]
  omega

/-- Fix zero and reverse the interval from one through `d - 1`. -/
def reverseTail (i : Fin d) : Fin d :=
  ⟨if i.val = 0 then 0 else d - i.val, by
    have hd := Nat.zero_lt_of_lt i.isLt
    split
    · exact hd
    · exact Nat.sub_lt hd (Nat.pos_of_ne_zero ‹_›)⟩

theorem reverseTail_val (i : Fin d) :
    (reverseTail i).val = if i.val = 0 then 0 else d - i.val := rfl

theorem reverseTail_involutive : Function.Involutive (reverseTail (d := d)) := by
  intro i
  apply Fin.ext
  rw [reverseTail_val, reverseTail_val]
  by_cases hi : i.val = 0
  · rw [ite_eq_left hi, ite_eq_left rfl, hi]
  · have hpos : d - i.val ≠ 0 :=
      fun h => Nat.lt_irrefl d (Nat.lt_of_le_of_lt (Nat.le_of_sub_eq_zero h) i.isLt)
    rw [ite_eq_right hi, ite_eq_right hpos]
    obtain ⟨k, hk⟩ := Nat.le.dest (Nat.le_of_lt i.isLt)
    rw [sub_of_sum ((Nat.add_comm k i.val).trans hk)]
    exact sub_of_sum hk

/-- The new order is `0, d - 1, ..., 1`. Its inverse has the same formula. -/
def newOrder : Equiv.Perm (Fin d) := reverseTail_involutive.toPerm _

@[simp] theorem newOrder_newOrder (i : Fin d) : newOrder (newOrder i) = i :=
  reverseTail_involutive i

theorem newOrder_val (i : Fin d) :
    (newOrder i).val = if i.val = 0 then 0 else d - i.val := rfl

@[simp] theorem newOrder_zero [NeZero d] : newOrder (0 : Fin d) = 0 := by
  apply Fin.ext
  simp [newOrder_val]

theorem newOrder_pos (j : Fin d) (hj : 0 < j.val) : 0 < (newOrder j).val := by
  rw [newOrder_val, ite_eq_right hj.ne']
  omega

/-- The two positions compared by the GS inequality have the same matrix index. -/
theorem oldOrder_prev (j : Fin d) (hj : 0 < j.val) :
    oldOrder (prev j hj) = newOrder j := by
  apply Fin.ext
  rw [oldOrder_val, prev_val, newOrder_val, ite_eq_right hj.ne']
  omega

/-- For original index `j > 0`, its two positions are consecutive. -/
theorem prev_newOrder (j : Fin d) (hj : 0 < j.val) :
    prev (newOrder j) (newOrder_pos j hj) = oldOrder j := by
  apply oldOrder.injective
  rw [oldOrder_prev, newOrder_newOrder, oldOrder_oldOrder]

/-- Exact description of the strict new prefix in the original coordinates. -/
theorem newOrder_prefix (j : Fin d) (hj : 0 < j.val) :
    newOrder '' Set.Iio j = {l | l.val = 0 ∨ newOrder j < l} := by
  ext l
  have h : l ∈ newOrder '' Set.Iio j ↔ newOrder l < j := by
    constructor
    · rintro ⟨i, hi, rfl⟩
      rwa [newOrder_newOrder]
    · exact fun hi => ⟨newOrder l, hi, newOrder_newOrder _⟩
  rw [h, Set.mem_ofPred_eq, Fin.lt_def, Fin.lt_def, newOrder_val, newOrder_val, ite_eq_right hj.ne']
  split <;> omega

/-- A remainder may use column zero and the strictly larger matrix indices. -/
def ColumnSteps (C : Matrix (Fin d) (Fin d) ℤ) : Prop :=
  ∀ j : Fin d, 0 < j.val → ∃ a : ℤ, 1 ≤ a ∧
    a • C.col j - Pi.single j 1 ∈
      Submodule.span ℤ (C.col '' {l | l.val = 0 ∨ j < l})

/-- A singleton block has no noninitial steps. -/
theorem columnSteps_one (C : Matrix (Fin 1) (Fin 1) ℤ) : ColumnSteps C := by
  intro j hj
  omega

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : (Fin d → ℝ) →ₗ[ℝ] E) (C : Matrix (Fin d) (Fin d) ℤ)

/-- The original columns in their GS order. -/
def oldCols : Fin d → E := column f ∘ oldOrder

/-- The transformed columns in their GS order. -/
def newCols : Fin d → E := column (transform f C) ∘ newOrder

theorem oldCols_apply (i : Fin d) :
    oldCols f i = f (Pi.single (oldOrder i) 1) := rfl

theorem newCols_apply (i : Fin d) :
    newCols f C i = f (fun k => (C.col (newOrder i) k : ℝ)) := by
  rw [newCols, Function.comp_apply, column, transform, LinearMap.comp_apply,
    Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rfl

theorem newCols_zero [NeZero d] :
    newCols f C 0 = f (fun k => (C.col 0 k : ℝ)) := by
  rw [newCols_apply, newOrder_zero]

/-- Evaluation of integral coefficient vectors in the ambient real space. -/
def evalInt : (Fin d → ℤ) →+ E where
  toFun z := f (fun i => (z i : ℝ))
  map_zero' := by simp only [Pi.zero_apply, Int.cast_zero]; exact map_zero f
  map_add' x y := by
    change f (fun i => ((x + y) i : ℝ)) = f _ + f _
    rw [← map_add]
    congr 1
    ext i
    simp

theorem evalInt_single (j : Fin d) : evalInt f (Pi.single j 1) = column f j := by
  change f (fun i => ((Pi.single j 1 : Fin d → ℤ) i : ℝ)) = f (Pi.single j 1)
  congr 1
  ext i
  simp [Pi.single_apply, apply_ite]

theorem evalInt_col (j : Fin d) :
    evalInt f (C.col j) = column (transform f C) j := by
  rw [column, transform, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rfl

/-- Integer-span certificates map into the real span of the same columns,
without any assumption on the rank of the linear map or of the matrix. -/
theorem evalInt_mem_span {s : Set (Fin d)} {z : Fin d → ℤ}
    (hz : z ∈ Submodule.span ℤ (C.col '' s)) :
    evalInt f z ∈ Submodule.span ℝ (column (transform f C) '' s) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [evalInt_col]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ _ hx

/-- Transport an individual matrix certificate, preserving its coefficient. -/
theorem matrix_remainder (j : Fin d) (hj : 0 < j.val) {a : ℤ}
    (hm : a • C.col (newOrder j) - Pi.single (newOrder j) 1 ∈
      Submodule.span ℤ (C.col '' {l | l.val = 0 ∨ newOrder j < l})) :
    (a : ℝ) • newCols f C j - oldCols f (prev j hj) ∈
      Submodule.span ℝ (newCols f C '' Set.Iio j) := by
  have h := evalInt_mem_span f C hm
  rw [map_sub, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, evalInt_col, evalInt_single,
    ← newOrder_prefix j hj] at h
  rw [newCols, oldCols, Function.comp_apply, Function.comp_apply, oldOrder_prev,
    Set.image_comp]
  exact h

variable {C}

/-- The matrix hypothesis gives the shifted real-column relations over any prefix. -/
theorem ColumnSteps.shifted (hc : ColumnSteps C) (S : Submodule ℝ E) :
    Shifted S (oldCols f) (newCols f C) := by
  apply Shifted.enlarge (S := ⊥) _ bot_le
  intro j hj
  obtain ⟨a, ha, hm⟩ := hc (newOrder j) (newOrder_pos j hj)
  rw [prefixSpan_bot]
  exact ⟨a, ha, matrix_remainder f C j hj hm⟩

/-- The columns of a linear map, enumerated in any order, span its range. -/
theorem span_column_perm (p : Equiv.Perm (Fin d)) :
    Submodule.span ℝ (Set.range (column f ∘ p)) = LinearMap.range f := by
  have hc : column f = f ∘ (Pi.basisFun ℝ (Fin d)) := by
    ext i
    rw [Function.comp_apply, Pi.basisFun_apply]
    rfl
  rw [p.surjective.range_comp, hc, Set.range_comp, ← Submodule.map_span,
    (Pi.basisFun ℝ (Fin d)).span_eq, Submodule.map_top]

theorem span_oldCols : Submodule.span ℝ (Set.range (oldCols f)) = LinearMap.range f :=
  span_column_perm f oldOrder

theorem span_newCols (C : Matrix (Fin d) (Fin d) ℤ) :
    Submodule.span ℝ (Set.range (newCols f C)) = LinearMap.range (transform f C) :=
  span_column_perm (transform f C) newOrder

/-- Every new column lies in the old block, even for singular matrices. -/
theorem newCols_mem_old (S : Submodule ℝ E) (C : Matrix (Fin d) (Fin d) ℤ) (i : Fin d) :
    newCols f C i ∈ prefixSpan S (oldCols f) d := by
  rw [prefixSpan_end, span_oldCols, newCols_apply]
  exact (show LinearMap.range f ≤ S ⊔ LinearMap.range f from le_sup_right) ⟨_, rfl⟩

/-- A nonzero determinant suffices over the reals, without requiring
an integral inverse. The ambient linear map can have a kernel. -/
theorem span_eq_of_det (hdet : C.det ≠ 0) :
    Submodule.span ℝ (Set.range (newCols f C)) = Submodule.span ℝ (Set.range (oldCols f)) := by
  rw [span_newCols, span_oldCols, transform]
  apply LinearMap.range_comp_of_range_eq_top
  rw [LinearMap.range_eq_top]
  apply Matrix.mulVec_surjective_iff_isUnit.mpr
  rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_iff_ne_zero]
  exact Int.cast_ne_zero.mpr hdet

theorem matrix_end_eq (S : Submodule ℝ E) (hdet : C.det ≠ 0) :
    prefixSpan S (newCols f C) d = prefixSpan S (oldCols f) d := by
  rw [prefixSpan_end, prefixSpan_end, span_eq_of_det f hdet]

/-- The determinant hypothesis can equivalently be supplied as integer rank. -/
theorem rank_eq_iff_det_ne_zero : C.rank = d ↔ C.det ≠ 0 := by
  rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_col_iff,
    linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
    Matrix.rank_eq_finrank_span_cols, eq_comm]

end

end CVPRelease.GS
