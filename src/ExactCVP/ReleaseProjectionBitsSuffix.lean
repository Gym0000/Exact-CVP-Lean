import ExactCVP.ReleaseProjectionBitsUniform

/-!
# Reusing the original bounds on a projected suffix

Deleting columns killed by a cut leaves a rectangular matrix in the
original ambient coordinates. A further cut in that matrix agrees with
the corresponding cut in the original input. In particular the new GS
table is the tail of the old one, with exactly the same reduced fields.
-/

namespace CVPRelease.ProjectionBits

open Spec Spine CVPBase RationalChart ChartBasis
open scoped Matrix

variable {m n k B : ℕ} (A : Basis m n) (hk : k ≤ n)

/-- Keep the projected columns from index `k` onward, in their original order. -/
def suffixBasis : Basis m (n-k) :=
  fun r j => projectOff A k (fun i => A i (suffixIndex hk j)) r

theorem suffixBasis_col (j : Fin (n-k)) :
    (suffixBasis A hk).col j = projectOff A k (A.col (suffixIndex hk j)) := rfl

/-- All columns strictly before the cut disappear, even for dependent inputs. -/
theorem projectOff_col_zero {j : Fin n} (hj : j.val < k) :
    projectOff A k (A.col j) = 0 := by
  rw [projectOff_eq, ← LinearMap.mem_ker, ker_projectAway, rationalSpan_prefixLattice]
  exact mem_prefixSpan ℚ A.col hj

/-- Projecting the first `k + l` columns kills the first `k` and leaves
exactly the span of the next `l` projected columns. -/
theorem suffix_prefixSpan (l : ℕ) :
    prefixSpan ℚ (suffixBasis A hk).col l =
      (prefixSpan ℚ A.col (k + l)).map (projectAway (prefixSpan ℚ A.col k)) := by
  unfold prefixSpan
  rw [Submodule.map_span, Set.image_image]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    rw [suffixBasis_col, projectOff_eq, rationalSpan_prefixLattice]
    exact Submodule.subset_span ⟨suffixIndex hk j, Nat.add_lt_add_left hj k, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change j.val < k + l at hj
    change projectAway (prefixSpan ℚ A.col k) (A.col j) ∈ _
    rw [← rationalSpan_prefixLattice, ← projectOff_eq]
    rcases lt_or_ge j.val k with h | h
    · rw [projectOff_col_zero A h]
      exact Submodule.zero_mem _
    · let i : Fin (n-k) := ⟨j.val - k, Nat.sub_lt_sub_right h j.isLt⟩
      have hi : i.val < l := by change j.val - k < l; omega
      have he : suffixIndex hk i = j := Fin.ext (Nat.add_sub_of_le h)
      exact Submodule.subset_span ⟨i, hi, by rw [suffixBasis_col, he]⟩

/-- Successive cuts compose by addition for any input and any target. -/
theorem projectOff_suffix (l : ℕ) (t : Fin m → ℚ) :
    projectOff (suffixBasis A hk) l (projectOff A k t) = projectOff A (k + l) t := by
  simp only [projectOff_eq, rationalSpan_prefixLattice, suffix_prefixSpan]
  exact projectAway_map_projectAway (prefixSpan_mono ℚ A.col (Nat.le_add_right k l)) t

theorem rationalGS_suffix (j : Fin (n-k)) :
    rationalGS (suffixBasis A hk) j = rationalGS A (suffixIndex hk j) := by
  rw [rationalGS_eq_projectOff, suffixBasis_col, projectOff_suffix, rationalGS_eq_projectOff]
  rfl

theorem gsLengthSq_suffix (j : Fin (n-k)) :
    gsLengthSq (suffixBasis A hk) j = gsLengthSq A (suffixIndex hk j) := by
  rw [gsLengthSq, rationalGS_suffix, gsLengthSq]

variable {A}

theorem suffix_independent (hA : LinearIndependent ℚ A.col) :
    LinearIndependent ℚ (suffixBasis A hk).col := by
  rw [linearIndependent_iff_gsLengthSq_pos]
  intro j
  rw [gsLengthSq_suffix]
  exact (linearIndependent_iff_gsLengthSq_pos A).mp hA _

/-- A budget that can be passed unchanged from a call to any of its suffixes. -/
structure Bounds (b : ℕ) (A : Basis m n) (t : Fin m → ℚ) : Prop where
  target : ∀ k ≤ n, ∀ r, Fits b (projectOff A k t r)
  column : ∀ k ≤ n, ∀ j r, Fits b (projectOff A k (A.col j) r)
  normSq : ∀ k ≤ n, Fits b (projectOff A k t ⬝ᵥ projectOff A k t)
  gs : ∀ j r, Fits b (rationalGS A j r)
  lengthSq : ∀ j, Fits b (gsLengthSq A j)

variable {b : ℕ} {t : Fin m → ℚ}

/-- Initialize the invariant once, using the dimensions of the original input. -/
theorem bounds (hA : LinearIndependent ℚ A.col)
    (ha : ∀ i j, Fits B (A i j)) (ht : ∀ i, Fits B (t i)) : Bounds (poly m n B) A t where
  target _ hk := projectOff_fits hA ha ht hk
  column _ hk := projectOff_col_fits hA ha hk
  normSq _ hk := projectOff_sq_fits hA ha ht hk
  gs := rationalGS_fits hA ha
  lengthSq := gsLengthSq_fits hA ha

/-- Read the current unprojected fields at the empty cut. -/
theorem Bounds.inputs (h : Bounds b A t) :
    (∀ r j, Fits b (A r j)) ∧ ∀ r, Fits b (t r) := by
  have hc := h.column 0 (Nat.zero_le n)
  have ht := h.target 0 (Nat.zero_le n)
  simp only [projectOff_zero] at hc ht
  exact ⟨fun r j => hc j r, ht⟩

/-- This step consumes no extra bits and can be iterated without another
rank or input-width argument. -/
theorem Bounds.suffix (h : Bounds b A t) :
    Bounds b (suffixBasis A hk) (projectOff A k t) where
  target l hl r := by
    rw [projectOff_suffix]
    exact h.target (k + l) (by omega) r
  column l hl j r := by
    rw [suffixBasis_col, projectOff_suffix]
    exact h.column (k + l) (by omega) _ r
  normSq l hl := by
    rw [projectOff_suffix]
    exact h.normSq (k + l) (by omega)
  gs j r := by
    rw [rationalGS_suffix]
    exact h.gs _ r
  lengthSq j := by
    rw [gsLengthSq_suffix]
    exact h.lengthSq _

/-- Recomputing the entire suffix table uses the original budget. -/
theorem suffix_fits (hA : LinearIndependent ℚ A.col)
    (ha : ∀ i j, Fits B (A i j)) (ht : ∀ i, Fits B (t i)) :
    Bounds (poly m n B) (suffixBasis A hk) (projectOff A k t) :=
  (bounds hA ha ht).suffix hk

end CVPRelease.ProjectionBits
