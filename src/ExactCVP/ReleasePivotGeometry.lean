import ExactCVP.ReleasePivotColumns

/-!
# Gram–Schmidt control for an arbitrary suffix

No injectivity or rank hypothesis is required. The short-vector test only
sees the orthogonal projection off the preceding subspace.
-/

namespace CVPRelease.Pivot

open LinftySVP.Layered.Main CVP.FlagBasis GS InnerProductSpace

variable {n a p : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : (Fin n → ℝ) →ₗ[ℝ] E) (z : Fin n → ℤ)

/-- Right multiplication by the pivot preserves the entire integer lattice. -/
theorem lattice_pivot : lattice (transform f (pivot z)) = lattice f :=
  lattice_transform f (Matrix.mul_nonsing_inv _ (pivot_unit z))

/-- Exact first-column equation in the ambient space. -/
theorem column_first (hn : 0 < n) :
    ((Finset.univ.gcd z : ℤ) : ℝ) • column (transform f (pivot z)) ⟨0,hn⟩ =
      f (fun i => (z i : ℝ)) := by
  rw [← evalInt_col, Int.cast_smul_eq_zsmul, ← map_zsmul, gcd_smul_pivot_col]
  rfl

variable [FiniteDimensional ℝ E] (S : Submodule ℝ E) {R : ℝ}

/-- Use the checked replacement theorem with the actual untouched columns. -/
theorem replace_block [NeZero a] (ha : a ≤ n) (x : Fin a → ℤ) (hx : x 0 ≠ 0)
    (short : ‖Sᗮ.starProjection (blockMap a f (fun i => (x i : ℝ)))‖ ≤ R)
    (hold : ∀ i, ‖gs S (column f) i‖ ≤ R) :
    ∀ i, ‖gs S (column (transform f (restore n (C5.completion x)))) i‖ ≤ R := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [column_append (a := a) (b := b)] at hold
  rw [transform_append]
  exact HKZBlock.replace x (blockMap a f) S hx _ short hold

/-- The bound is on the actual output columns, in increasing suffix order.
The zero vector gives the identity, even when the suffix is empty. -/
theorem gs_bound (short : ‖Sᗮ.starProjection (f (fun i => (z i : ℝ)))‖ ≤ R)
    (hold : ∀ i, ‖gs S (column f) i‖ ≤ R) :
    ∀ i, ‖gs S (column (transform f (pivot z))) i‖ ≤ R := by
  by_cases hz : z = 0
  · rw [hz, pivot_zero, transform_one]
    exact hold
  let _ : NeZero (active z) := ⟨(active_pos hz).ne'⟩
  rw [pivot_eq]
  apply replace_block f S (active_le z) (input z) (input_first hz) _ hold
  rwa [blockMap_input]

/-- After the active interval the full residual vectors agree. -/
theorem restore_gs_tail (ha : a ≤ n) (D : Matrix (Fin a) (Fin a) ℤ)
    (hdet : D.det ≠ 0) (i : Fin n) (hi : a ≤ i.val) :
    gs S (column (transform f (restore n D))) i = gs S (column f) i := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha
  let j : Fin b := ⟨i.val - a, by omega⟩
  have eq : i = Fin.natAdd a j := Fin.ext (Nat.add_sub_of_le hi).symm
  rw [eq]
  conv_rhs => rw [column_append (a := a) (b := b)]
  rw [transform_append]
  exact matrix_suffix_gs _ _ hdet _ j

theorem gs_tail (i : Fin n) (hi : active z ≤ i.val) :
    gs S (column (transform f (pivot z))) i = gs S (column f) i := by
  rw [pivot_eq]
  exact restore_gs_tail f S (active_le z) _ (Completion.completion_unit _).ne_zero i hi

/-- Within the block, each noninitial residual is bounded by its old predecessor. -/
theorem restore_gs_le [NeZero a] (ha : a ≤ n) (x : Fin a → ℤ) (hx : x 0 ≠ 0)
    (i : Fin n) (hi : i.val < a) (hp : 0 < i.val) :
    ‖gs S (column (transform f (restore n (C5.completion x)))) i‖ ≤
      ‖gs S (column f) (prev i hp)‖ := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha
  let j : Fin a := ⟨i.val,hi⟩
  change ‖gs S _ (Fin.castAdd b j)‖ ≤ ‖gs S _ (Fin.castAdd b (prev j hp))‖
  conv_rhs => rw [column_append (a := a) (b := b)]
  rw [transform_append, gs_append_left, gs_append_left]
  exact (HKZBlock.column_steps x hx).gs_le _ _ j hp

theorem gs_le (i : Fin n) (hi : i.val < active z) (hp : 0 < i.val) :
    ‖gs S (column (transform f (pivot z))) i‖ ≤ ‖gs S (column f) (prev i hp)‖ := by
  have hz : z ≠ 0 := by
    intro h
    rw [(active_eq_zero_iff z).mpr h] at hi
    exact Nat.not_lt_zero _ hi
  let _ : NeZero (active z) := ⟨(active_pos hz).ne'⟩
  rw [pivot_eq]
  exact restore_gs_le f S (active_le z) (input z) (input_first hz) i hi hp

/-- The first residual is the projected input divided by the positive gcd. -/
theorem gs_first (hn : 0 < n) :
    ((Finset.univ.gcd z : ℤ) : ℝ) • gs S (column (transform f (pivot z))) ⟨0,hn⟩ =
      Sᗮ.starProjection (f (fun i => (z i : ℝ))) := by
  simp only [gs, prefixSpan_zero]
  rw [← map_smul, column_first]

/-- A concrete list of preceding columns can be retained as well. -/
theorem gs_append_bound (v : Fin p → E)
    (short : ‖(prefixSpan S v p)ᗮ.starProjection (f (fun i => (z i : ℝ)))‖ ≤ R)
    (hold : ∀ i, ‖gs S (Fin.append v (column f)) i‖ ≤ R) :
    ∀ i, ‖gs S (Fin.append v (column (transform f (pivot z)))) i‖ ≤ R := by
  rw [gs_append_bound_iff] at hold ⊢
  exact ⟨hold.1, gs_bound f z _ short hold.2⟩

#print axioms lattice_pivot
#print axioms column_first
#print axioms gs_bound
#print axioms gs_first
#print axioms gs_le
#print axioms gs_tail
#print axioms gs_append_bound

end CVPRelease.Pivot
