import ExactCVP.ReleaseGS
import ExactCVP.ReleaseCompletion
import ExactCVP.ReleaseC5Completion
import ExactCVP.ReleaseLiteral

/-!
# Reverse the active interval to reuse the existing C5 returning program

Only the suffix through the last nonzero input coefficient is active. For
that interval the reversed leading coefficient is nonzero. The remaining
columns may be kept verbatim. Only projected shortness is used.
-/
namespace CVPRelease.HKZBlock
open LinftySVP.Layered.Main LinftySVP.Layered.Main.C5 CVPRelease.GS
open InnerProductSpace
variable {d n : ℕ} [NeZero d] (z : Coeff d)

theorem column_steps (h : z 0 ≠ 0) : ColumnSteps (C5.completion z) := by
  intro j hj
  obtain ⟨a, ha, v, hv, eq⟩ := Completion.completion_span z (NeZero.pos d) h j hj
  refine ⟨a, ha, ?_⟩
  rw [eq, add_sub_cancel_left]
  refine Submodule.span_mono (Set.image_mono ?_) hv
  rintro i (rfl | hi)
  · exact Or.inl rfl
  · exact Or.inr hi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : (Fin d → ℝ) →ₗ[ℝ] E) (S : Submodule ℝ E)

theorem projected_le (h : z 0 ≠ 0) :
    ‖Sᗮ.starProjection (f (fun k => ((C5.completion z).col 0 k : ℝ)))‖ ≤
      ‖Sᗮ.starProjection (f (fun k => (z k : ℝ)))‖ := by
  let a := Finset.univ.gcd z
  let c := (C5.completion z).col 0
  have eq : a • c = z := Completion.gcd_smul_completion_col z (NeZero.pos d)
  have ha : a ≠ 0 := by
    intro e
    rw [e,zero_smul] at eq
    exact h (congrFun eq.symm 0)
  have mag : (1:ℝ) ≤ ‖(a:ℝ)‖ := by
    rw [Real.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast (show (1:ℤ) ≤ |a| from (abs_pos.mpr ha))
  have image : (fun k => (z k : ℝ)) = (a:ℝ) • fun k => (c k:ℝ) := by
    funext i
    have hi : a * c i = z i := congrFun eq i
    simp only [Pi.smul_apply, smul_eq_mul, ← Int.cast_mul, hi]
  rw [image, map_smul, map_smul, norm_smul]
  exact le_mul_of_one_le_left (norm_nonneg _) mag

theorem replace (h : z 0 ≠ 0) (t : Fin n → E) {R : ℝ}
    (short : ‖Sᗮ.starProjection (f (fun k => (z k:ℝ)))‖ ≤ R)
    (hold : ∀ i, ‖gs S (Fin.append (oldCols f) t) i‖ ≤ R) :
    ∀ j, ‖gs S (Fin.append (newCols f (C5.completion z)) t) j‖ ≤ R := by
  rw [gs_append_bound_iff] at hold ⊢
  refine ⟨(column_steps z h).gs_bound f S ((projected_le z f S h).trans short) hold.1, ?_⟩
  rw [matrix_end_eq f _ (Completion.completion_unit z).ne_zero]
  exact hold.2

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (Stored)
open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion
  (Layout Ports requiredWidth magnitude stepBound writes)

/-- Geometry and charged computation refer to the same stored matrix.
This is a resident transformation, before materializing the changed basis. -/
theorem machine (h : z 0 ≠ 0) (t : Fin n → E) {R : ℝ}
    (short : ‖Sᗮ.starProjection (f (fun k => (z k:ℝ)))‖ ≤ R)
    (hold : ∀ i, ‖gs S (Fin.append (oldCols f) t) i‖ ≤ R)
    {w : Window} (l : Layout w d) {m : Memory} (port : Ports l z m)
    (wide : requiredWidth d (magnitude z) ≤ (w.env 0).width) :
    ∃ u k D, Steps w C5Text.code m u k ∧ k ≤ stepBound d (magnitude z).size ∧
      SameOutside (writes l.mat d) m u ∧ Ports l z u ∧ Stored u l.mat D ∧
      IsUnit D.det ∧ D.col 0 = Completion.primitiveCoeffs z ∧
      ∀ j, ‖gs S (Fin.append (newCols f D) t) j‖ ≤ R := by
  obtain ⟨u,k,path,charge,fr,ports,store⟩ :=
    LinftySVP.Layered.Main.Impl.ReduceBasis.Completion.run l z port wide
  have hz : z ≠ 0 := fun e => h (congrFun e 0)
  exact ⟨u,k,C5.completion z,path,charge,fr,ports,store,Completion.completion_unit z,
    Completion.completion_first z hz (NeZero.pos d), replace z f S h t short hold⟩

end CVPRelease.HKZBlock
