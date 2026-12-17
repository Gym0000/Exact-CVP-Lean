import CVP.FlagBasis
import Mathlib
import ExactCVP.ReleaseGSMatrix

/-!
# Gram–Schmidt bounds for reversed Bézout completions

* `gramSchmidt_bound_of_remainders` uses the real column relations directly.
* `ColumnSteps.gramSchmidt_le` and `ColumnSteps.gramSchmidt_bound` take integer
  certificates in the original matrix order.
* `matrix_suffix_span` and `matrix_suffix_gs` preserve the entire suffix for a
  nonsingular change of coordinates.
* `ColumnSteps.gramSchmidt_replace` transfers a bound across a block replacement
  with arbitrary unchanged columns before and after the block.

The order of the original columns is `d - 1, ..., 0`. The transformed block
is read in order `0, d - 1, ..., 1`. Rank is used only for the completed span
and the suffix.
-/

namespace CVPRelease.GS

open InnerProductSpace Module

variable {d m n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Columns

variable {f g : Fin d → E} {S : Submodule ℝ E}

/-- The empty-prefix version of the relation in ordinary column notation. -/
theorem shifted_bot_iff : Shifted ⊥ f g ↔
    ∀ (j : Fin d) (hj : 0 < j.val), ∃ a : ℤ, 1 ≤ a ∧
      (a : ℝ) • g j - f (prev j hj) ∈ Submodule.span ℝ (g '' Set.Iio j) := by
  simp only [Shifted, prefixSpan_bot]

variable [FiniteDimensional ℝ E]

/-- A bound for the entire block. There is no independence hypothesis. -/
theorem gramSchmidt_bound_of_remainders [NeZero d] {R : ℝ}
    (hfirst : ‖g 0‖ ≤ R)
    (hstep : ∀ (j : Fin d) (hj : 0 < j.val), ∃ a : ℤ, 1 ≤ a ∧
      (a : ℝ) • g j - f (prev j hj) ∈ Submodule.span ℝ (g '' Set.Iio j))
    (hold : ∀ i, ‖gramSchmidt ℝ f i‖ ≤ R) (j : Fin d) :
    ‖gramSchmidt ℝ g j‖ ≤ R :=
  (shifted_bot_iff.mpr hstep).gramSchmidt_bound hfirst hold j

/-- The same comparison inside a longer sequence with the prefix `p`. -/
theorem Shifted.gramSchmidt_append_le (p : Fin m → E)
    (h : Shifted (Submodule.span ℝ (Set.range p)) f g) (j : Fin d) (hj : 0 < j.val) :
    ‖gramSchmidt ℝ (Fin.append p g) (Fin.natAdd m j)‖ ≤
      ‖gramSchmidt ℝ (Fin.append p f) (Fin.natAdd m (prev j hj))‖ := by
  rw [gramSchmidt_append_right, gramSchmidt_append_right]
  exact h.gs_le j hj

/-- Ordinary linear independence suffices when the relations and the
first-column membership are given before adjoining a fixed subspace. -/
theorem Shifted.span_eq_of_linearIndependent [NeZero d] (h : Shifted ⊥ f g)
    (hfirst : g 0 ∈ Submodule.span ℝ (Set.range f)) (hrank : LinearIndependent ℝ g) :
    Submodule.span ℝ (Set.range g) = Submodule.span ℝ (Set.range f) := by
  have hf : g 0 ∈ prefixSpan ⊥ f d := by simpa only [prefixSpan_end, bot_sup_eq]
  have hd : finrank ℝ (prefixSpan ⊥ g d) = finrank ℝ (⊥ : Submodule ℝ E) + d := by
    rw [prefixSpan_end, bot_sup_eq, finrank_span_eq_card hrank, Fintype.card_fin,
      finrank_bot, zero_add]
  simpa only [prefixSpan_end, bot_sup_eq] using h.end_eq_of_fullRank hf hd

/-- In the relative full-rank case every later prefix has the same span. -/
theorem Shifted.suffix_span [NeZero d] (h : Shifted S f g)
    (hfirst : g 0 ∈ prefixSpan S f d)
    (hrank : finrank ℝ (prefixSpan S g d) = finrank ℝ S + d) (t : Fin n → E) (k : ℕ) :
    prefixSpan S (Fin.append g t) (d + k) = prefixSpan S (Fin.append f t) (d + k) := by
  rw [prefixSpan_append_right, prefixSpan_append_right, h.end_eq_of_fullRank hfirst hrank]

/-- A uniform bound splits into the bound for the first part and that
for the second part relative to the completed span of the first. -/
theorem gs_append_bound_iff (S : Submodule ℝ E) (f : Fin d → E) (t : Fin n → E) (R : ℝ) :
    (∀ i, ‖gs S (Fin.append f t) i‖ ≤ R) ↔
      (∀ i, ‖gs S f i‖ ≤ R) ∧ (∀ i, ‖gs (prefixSpan S f d) t i‖ ≤ R) := by
  constructor
  · intro h
    exact ⟨fun i => by simpa only [gs_append_left] using h (Fin.castAdd n i),
      fun i => by simpa only [gs_append_right] using h (Fin.natAdd d i)⟩
  · rintro ⟨hf, ht⟩ i
    cases i using Fin.addCases with
    | left i => rw [gs_append_left]; exact hf i
    | right i => rw [gs_append_right]; exact ht i

end Columns

section Matrix

variable (f : (Fin d → ℝ) →ₗ[ℝ] E) {C : Matrix (Fin d) (Fin d) ℤ}

/-- After a full-rank block, every prefix of a common suffix gives equal spans. -/
theorem matrix_suffix_span (S : Submodule ℝ E) (hdet : C.det ≠ 0) (t : Fin n → E) (k : ℕ) :
    prefixSpan S (Fin.append (newCols f C) t) (d + k) =
      prefixSpan S (Fin.append (oldCols f) t) (d + k) := by
  rw [prefixSpan_append_right, prefixSpan_append_right, matrix_end_eq f S hdet]

variable [FiniteDimensional ℝ E]

/-- All residual vectors after the block are unchanged, including zero ones. -/
theorem matrix_suffix_gs (S : Submodule ℝ E) (hdet : C.det ≠ 0) (t : Fin n → E) (i : Fin n) :
    gs S (Fin.append (newCols f C) t) (Fin.natAdd d i) =
      gs S (Fin.append (oldCols f) t) (Fin.natAdd d i) := by
  rw [gs_append_right, gs_append_right, matrix_end_eq f S hdet]

/-- Pointwise comparison over any fixed preceding subspace. -/
theorem ColumnSteps.gs_le (hc : ColumnSteps C) (S : Submodule ℝ E)
    (j : Fin d) (hj : 0 < j.val) :
    ‖gs S (newCols f C) j‖ ≤ ‖gs S (oldCols f) (prev j hj)‖ :=
  (hc.shifted f S).gs_le j hj

/-- In the original matrix indexing, the two lengths at the same column
index satisfy the sharper inequality with the supplied multiplier. -/
theorem ColumnSteps.scaled_gs_le (hc : ColumnSteps C) (S : Submodule ℝ E)
    (j : Fin d) (hj : 0 < j.val) {a : ℤ}
    (hm : a • C.col j - Pi.single j 1 ∈
      Submodule.span ℤ (C.col '' {l | l.val = 0 ∨ j < l})) :
    |(a : ℝ)| * ‖gs S (newCols f C) (newOrder j)‖ ≤ ‖gs S (oldCols f) (oldOrder j)‖ := by
  rw [← prev_newOrder j hj]
  apply (hc.shifted f S).scaled_le
  have h := matrix_remainder f C (newOrder j) (newOrder_pos j hj) (a := a)
    (by rwa [newOrder_newOrder])
  exact (show Submodule.span ℝ (newCols f C '' Set.Iio (newOrder j)) ≤
    prefixSpan S (newCols f C) (newOrder j).val from le_sup_right) h

/-- With a fixed prefix the first column only needs to be short modulo `S`. -/
theorem ColumnSteps.gs_bound [NeZero d] (hc : ColumnSteps C) (S : Submodule ℝ E) {R : ℝ}
    (hfirst : ‖Sᗮ.starProjection (f (fun k => (C.col 0 k : ℝ)))‖ ≤ R)
    (hold : ∀ i, ‖gs S (oldCols f) i‖ ≤ R) (j : Fin d) :
    ‖gs S (newCols f C) j‖ ≤ R := by
  refine (hc.shifted f S).gs_bound ?_ hold j
  simpa only [gs, Fin.val_zero, prefixSpan_zero, newCols_zero]

/-- Pointwise comparison in the recursive Gram–Schmidt algorithm. -/
theorem ColumnSteps.gramSchmidt_le (hc : ColumnSteps C) (j : Fin d) (hj : 0 < j.val) :
    ‖gramSchmidt ℝ (newCols f C) j‖ ≤ ‖gramSchmidt ℝ (oldCols f) (prev j hj)‖ :=
  (hc.shifted f ⊥).gramSchmidt_le j hj

/-- A bound on the leading transformed column and on the old GS lengths
suffices for the new GS lengths, even for a singular transformation. -/
theorem ColumnSteps.gramSchmidt_bound [NeZero d] (hc : ColumnSteps C) {R : ℝ}
    (hfirst : ‖f (fun k => (C.col 0 k : ℝ))‖ ≤ R)
    (hold : ∀ i, ‖gramSchmidt ℝ (oldCols f) i‖ ≤ R) (j : Fin d) :
    ‖gramSchmidt ℝ (newCols f C) j‖ ≤ R :=
  (hc.shifted f ⊥).gramSchmidt_bound (by rwa [newCols_zero]) hold j

/-- Replace a block between an arbitrary prefix and suffix. The determinant
is needed to preserve the suffix. No rank hypothesis on `f`, the prefix,
or the suffix is imposed. -/
theorem ColumnSteps.gramSchmidt_replace [NeZero d] (hc : ColumnSteps C) (hdet : C.det ≠ 0)
    (p : Fin m → E) (t : Fin n → E) {R : ℝ}
    (hfirst : ‖f (fun k => (C.col 0 k : ℝ))‖ ≤ R)
    (hold : ∀ i, ‖gramSchmidt ℝ (Fin.append p (Fin.append (oldCols f) t)) i‖ ≤ R) :
    ∀ i, ‖gramSchmidt ℝ (Fin.append p (Fin.append (newCols f C) t)) i‖ ≤ R := by
  simp only [← gs_bot, gs_append_bound_iff] at hold ⊢
  refine ⟨hold.1, (hc.shifted f _).gs_bound_of_norm ?_ hold.2.1, ?_⟩
  · rwa [newCols_zero]
  · rw [matrix_end_eq f _ hdet]
    exact hold.2.2

end Matrix

end CVPRelease.GS
