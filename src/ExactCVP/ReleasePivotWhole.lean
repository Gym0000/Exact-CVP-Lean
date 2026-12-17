import ExactCVP.ReleasePivotBasis

/-!
# A full step with fixed preceding columns
-/

namespace CVPRelease.Pivot

open CVP.FlagBasis GS InnerProductSpace Pick

variable {n j : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : (Fin n → ℝ) →ₗ[ℝ] E) (z : Fin (n-j) → ℤ)

theorem lattice_atColumn : lattice (transform B (atColumn n j z)) = lattice B :=
  lattice_transform B (Matrix.mul_nonsing_inv _ (atColumn_unit z))

theorem flag_atColumn : flag (transform B (atColumn n j z)) j = flag B j := by
  simpa only [flag, atColumn, prefixSpan, bot_sup_eq] using span_embed_before B (pivot z) ⊥ le_rfl

variable [FiniteDimensional ℝ E] {R : ℝ}

/-- Changing the whole basis and then taking its projected suffix is the
same as applying the suffix pivot to the original projected map. -/
theorem suffix_atColumn :
    Pick.suffix (transform B (atColumn n j z)) j = transform (Pick.suffix B j) (pivot z) := by
  apply LinearMap.ext
  intro x
  rw [← project_rawSuffix, flag_atColumn]
  unfold atColumn
  rw [rawSuffix_embed, transform, transform, LinearMap.comp_apply, LinearMap.comp_apply,
    project_rawSuffix]

/-- Full-basis bound relative to any external subspace. -/
theorem gs_atColumn (S : Submodule ℝ E)
    (short : ‖(prefixSpan S (column B) j)ᗮ.starProjection
      (rawSuffix B j (fun i => (z i : ℝ)))‖ ≤ R)
    (hold : ∀ i, ‖gs S (column B) i‖ ≤ R) :
    ∀ i, ‖gs S (column (transform B (atColumn n j z))) i‖ ≤ R := by
  have old (i : Fin (n-j)) :
      ‖gs (prefixSpan S (column B) j) (column (rawSuffix B j)) i‖ ≤ R := by
    rw [gs_rawSuffix]
    exact hold _
  intro i
  unfold atColumn
  rcases lt_or_ge i.val j with hi | hi
  · rw [gs_embed_before B (pivot z) S i hi]
    exact hold _
  · let k : Fin (n-j) := ⟨i.val-j,Nat.sub_lt_sub_right hi i.isLt⟩
    have eq : i = offset j k := Fin.ext (Nat.add_sub_of_le hi).symm
    rw [eq,gs_embed_offset]
    exact gs_bound _ z _ short old k

/-- The short vector may be supplied in the exact projected suffix used
by `Projector.image`, while the output columns remain unprojected. -/
theorem gramSchmidt_atColumn
    (short : ‖Pick.suffix B j (fun i => (z i : ℝ))‖ ≤ R)
    (hold : ∀ i, ‖gramSchmidt ℝ (column B) i‖ ≤ R) :
    ∀ i, ‖gramSchmidt ℝ (column (transform B (atColumn n j z))) i‖ ≤ R := by
  rw [← project_rawSuffix] at short
  have eq : prefixSpan ⊥ (column B) j = flag B j := by rw [prefixSpan, bot_sup_eq]; rfl
  rw [← eq] at short
  simpa only [gs_bot] using gs_atColumn B z ⊥ short (by simpa only [gs_bot])

/-- All Gram–Schmidt vectors outside the active interval are fixed. -/
theorem gs_outside (S : Submodule ℝ E) (i : Fin n) (hi : i.val < j ∨ j + active z ≤ i.val) :
    gs S (column (transform B (atColumn n j z))) i = gs S (column B) i := by
  unfold atColumn
  rcases hi with lo | high
  · exact gs_embed_before B _ S i lo
  · let k : Fin (n-j) := ⟨i.val-j,by omega⟩
    have eq : i = offset j k := Fin.ext (Nat.add_sub_of_le (by omega)).symm
    rw [eq, gs_embed_offset, gs_tail _ z _ k (by dsimp [k]; omega), gs_rawSuffix]

#print axioms lattice_atColumn
#print axioms flag_atColumn
#print axioms suffix_atColumn
#print axioms gs_atColumn
#print axioms gramSchmidt_atColumn
#print axioms gs_outside

end CVPRelease.Pivot
