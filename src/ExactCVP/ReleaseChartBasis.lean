import ExactCVP.ReleaseChart
import ExactCVP.ReleaseShear
import ExactCVP.ReleaseShortRank
import ExactCVP.ReleaseChartBasisShear

/-!
# Prefix charts for ordered integer lattices

* `directions` and `suffixEquiv` identify the saturated slice and the
  projected subgroup with their respective integer coordinate spaces.
* `data` is the resulting `Chart.Data`. Its unique zero-prefix section is
  characterized by `representative_iff`. See `split_apply` and `split_symm`
  for the full coordinate formulas.
* `shearedData` uses the original projected subgroup and suffix enumeration
  for all matrices and levels at a fixed cut. Theorems below compute the
  change of lift in original coordinates and cover the endpoint cuts.
-/

noncomputable section
namespace CVPRelease.ChartBasis

open CVP.BinaryFiber CVP.CircleKeys CVP.FlagBasis CVP.RankGap Shear ShortRank
open scoped InnerProductSpace Matrix

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Lifts

variable {d m k : ℕ} (B : (Fin (15*d+m) → ℝ) →ₗ[ℝ] E)
    (hB : Function.Injective B) (hk : k ≤ 15*d+m)
    (M : Maps (15*d) m) (J : ℕ) (hcut : 15*d ≤ k)

include hcut in
/-- The shear copies the whole tail after the cut, for every input. -/
theorem suffixCoeffs_applyT (x : Fin (15*d+m) → ℤ) :
    suffixCoeffs hk (applyT M J x) = suffixCoeffs hk x := by
  rw [applyT_eq]
  have fixed (i : Fin (15*d+m)) (hi : 15*d ≤ i.val) : (T M J *ᵥ x) i = x i := by
    cases i using Fin.addCases with
    | left i => exact (i.isLt.not_ge hi).elim
    | right j => exact mulVec_right M J x j
  exact funext fun j => fixed (suffixIndex hk j) (hcut.trans (Nat.le_add_right k j.val))

include hcut in
/-- In original coordinates the upper part of a zero-prefix lift is
exactly the binary matrix lift applied to the padded right block. -/
theorem applyT_zero_prefix_left (u : Fin (15*d+m-k) → ℤ) (i : Fin (15*d)) :
    applyT M J (concat (15*d+m) (0 : Fin k → ℤ) u) (i.castAdd m) =
      ∑ j : Fin m, ((M i j).val : ℤ) * concat (15*d+m) (0 : Fin k → ℤ) u (j.natAdd (15*d)) := by
  rw [applyT_eq, mulVec_left, concat_of_lt _ _ (i.castAdd m) (i.isLt.trans_le hcut), Pi.zero_apply,
    mul_zero, zero_add]

include hcut in
theorem applyT_zero_prefix_level (I : ℕ) (u : Fin (15*d+m-k) → ℤ) :
    applyT M J (concat (15*d+m) (0 : Fin k → ℤ) u) =
      applyT M I (concat (15*d+m) (0 : Fin k → ℤ) u) := by
  funext i
  cases i using Fin.addCases with
  | left i => rw [applyT_zero_prefix_left M J hcut, applyT_zero_prefix_left M I hcut]
  | right j => rw [applyT_eq, applyT_eq, mulVec_right, mulVec_right]

variable (p : projectedGroup (latticeGroup B) (flag B k))

/-- Actual flat coordinates to evaluate using the original basis. -/
theorem sheared_representative_applyT :
    ((shearedData B hB hk M J hcut).representative p : E) =
      evalInt B (applyT M J (concat (15*d+m) (0 : Fin k → ℤ) ((suffixEquiv B hB hk).symm p))) := by
  rw [sheared_representative, applyT_eq]
  exact transform_int B (T M J) _

/-- At fixed matrix the section is independent of level as an ambient
vector. The level still affects the prefix directions of the chart. -/
theorem sheared_representative_level (I : ℕ) :
    ((shearedData B hB hk M J hcut).representative p : E) =
      ((shearedData B hB hk M I hcut).representative p : E) := by
  rw [sheared_representative_applyT, sheared_representative_applyT,
    applyT_zero_prefix_level M J hcut I]

/-- Keeping both blocks of chart coordinates fixed changes the resulting
lattice point only in the original integer prefix. -/
theorem split_sub_mem_integerPrefix (z : Fin k → ℤ) :
    ((shearedData B hB hk M J hcut).split (p, z) : E) -
      ((data B hB hk).split (p, z) : E) ∈ integerPrefix B (15*d) := by
  rw [sheared_split_apply, split_apply]
  exact sub_mem_integerPrefix B M J (concat (15*d+m) z ((suffixEquiv B hB hk).symm p))

end Lifts

section Endpoints

variable {n : ℕ} (B : (Fin n → ℝ) →ₗ[ℝ] E) (hB : Function.Injective B)

/-- Cutting at zero preserves the whole lattice. -/
theorem projectedGroup_zero :
    projectedGroup (latticeGroup B) (flag B 0) = latticeGroup B := by
  apply SetLike.coe_injective
  rw [coe_projectedGroup]
  simp [projected, flag, Submodule.starProjection_top]

theorem split_zero (p : projectedGroup (latticeGroup B) (flag B 0)) (z : Fin 0 → ℤ) :
    ((data B hB (Nat.zero_le n)).split (p, z) : E) = (p : E) := by
  have h (x : E) : (flag B 0)ᗮ.starProjection x = x := by
    simp [flag, Submodule.starProjection_top]
  exact (h _).symm.trans ((data B hB (Nat.zero_le n)).project p z)

include hB in
/-- At the final cut the projected group is trivial, even in a larger
ambient space where the last flag need not be the entire space. -/
theorem projectedGroup_full :
    projectedGroup (latticeGroup B) (flag B n) = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨x, hx, rfl⟩
  exact (projection_eq_zero_iff (flag B n) x).mpr (lattice_subset_flag B hB hx)

theorem split_full (p : projectedGroup (latticeGroup B) (flag B n)) (z : Fin n → ℤ) :
    ((data B hB (le_refl n)).split (p, z) : E) = B (fun i => (z i : ℝ)) := by
  rw [split_apply]
  refine congrArg B (funext fun i => ?_)
  rw [concat_of_lt _ _ i i.isLt]

end Endpoints
end CVPRelease.ChartBasis
