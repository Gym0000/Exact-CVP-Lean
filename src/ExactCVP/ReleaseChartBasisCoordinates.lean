import ExactCVP.ReleaseChartBasisCoeffs

/-!
# Coordinates on the saturated slice and the orthogonal image

The kernel and equality of projected points are both detected by the last
`n - k` coordinates. In particular, the inverse of the suffix enumeration
recovers the same tuple from every lattice lift of a projected point.
-/

noncomputable section
namespace CVPRelease.ChartBasis

open CVP.FlagBasis CVP.RankGap Shear ShortRank
open scoped InnerProductSpace

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : (Fin n → ℝ) →ₗ[ℝ] E) (hB : Function.Injective B) (hk : k ≤ n)

omit [InnerProductSpace ℝ E] in
private theorem integerExpansion {A : AddSubgroup E} (f : (Fin n → ℤ) ≃+ A) (x : Fin n → ℤ) :
    (f x : E) = ∑ i, x i • (f (Pi.single i 1) : E) := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : Fin n → ℤ) := by
    funext j
    simp_rw [← Pi.single_smul', smul_eq_mul, mul_one, Finset.sum_apply]
    exact (Fintype.sum_pi_single j x).symm
  let g := A.subtype.comp f.toAddMonoidHom
  exact (congrArg g hx).trans ((map_sum g _ _).trans
    (Finset.sum_congr rfl fun i _ => map_zsmul g (x i) (Pi.single i 1)))

theorem evalInt_single (i : Fin n) :
    evalInt B (Pi.single i 1) = column B i := by
  refine congrArg B (funext fun j => ?_)
  simp [Pi.single_apply, apply_ite]

include hB in
/-- The real flag cuts out precisely the vanishing integer suffix. -/
theorem evalInt_mem_flag_iff (x : Fin n → ℤ) :
    evalInt B x ∈ flag B k ↔ suffixCoeffs hk x = 0 := by
  change B (fun i => (x i : ℝ)) ∈ flag B k ↔ _
  rw [mem_flag_iff B hB, suffixCoeffs_eq_zero_iff]
  simp only [Int.cast_eq_zero]

/-- Integral combinations of the first columns, with inverse obtained
by reading the original lattice coordinates of a point in the slice. -/
def directions : (Fin k → ℤ) ≃+ slice (latticeGroup B) (flag B k) where
  toFun z := ⟨evalInt B (concat n z 0), ⟨_, rfl⟩,
    (evalInt_mem_flag_iff B hB hk _).mpr (suffixCoeffs_concat hk z 0)⟩
  invFun x := prefixCoeffs hk (coords B hB ⟨x.val, x.property.1⟩)
  left_inv z := by
    change prefixCoeffs hk (coords B hB ((coords B hB).symm (concat n z 0))) = z
    rw [AddEquiv.apply_symm_apply, prefixCoeffs_concat]
  right_inv x := by
    let y : latticeGroup B := ⟨x.val, x.property.1⟩
    have hy : suffixCoeffs hk (coords B hB y) = 0 := by
      rw [← evalInt_mem_flag_iff B hB hk, evalInt_coords]
      exact x.property.2
    apply Subtype.ext
    change evalInt B (concat n (prefixCoeffs hk (coords B hB y)) 0) = x.val
    rw [← hy, concat_prefix_suffix, evalInt_coords]
  map_add' z w := by
    apply Subtype.ext
    change evalInt B (concat n (z+w) 0) = evalInt B (concat n z 0) + evalInt B (concat n w 0)
    rw [← map_add, ← concat_add, add_zero]

theorem directions_apply (z : Fin k → ℤ) :
    (directions B hB hk z : E) = evalInt B (concat n z 0) := rfl

theorem directions_symm_apply (x : slice (latticeGroup B) (flag B k)) :
    (directions B hB hk).symm x = prefixCoeffs hk (coords B hB ⟨x.val, x.property.1⟩) := rfl

theorem directions_single (i : Fin k) :
    (directions B hB hk (Pi.single i 1) : E) = column B (i.castLE hk) := by
  rw [directions_apply, concat_single_prefix hk, evalInt_single]

/-- The slice coordinates use the initial columns in their given order. -/
theorem directions_sum (z : Fin k → ℤ) :
    (directions B hB hk z : E) = ∑ i, z i • column B (i.castLE hk) := by
  simp_rw [integerExpansion (directions B hB hk) z, directions_single]

variable [FiniteDimensional ℝ E]

include hB in
/-- Equality after projection is exactly equality of the suffixes, even
when the columns do not span the ambient space. -/
theorem project_evalInt_eq_iff (x y : Fin n → ℤ) :
    (flag B k)ᗮ.starProjection (evalInt B x) = (flag B k)ᗮ.starProjection (evalInt B y) ↔
      suffixCoeffs hk x = suffixCoeffs hk y := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, projection_eq_zero_iff, evalInt_mem_flag_iff B hB hk]
  exact sub_eq_zero

/-- Project an integer combination into the actual image subgroup. -/
def projectedPoint (k : ℕ) : (Fin n → ℤ) →+ projectedGroup (latticeGroup B) (flag B k) :=
  ((flag B k)ᗮ.starProjection.toLinearMap.toAddMonoidHom.comp (evalInt B)).codRestrict
    (projectedGroup (latticeGroup B) (flag B k)) (fun x => ⟨_, ⟨x, rfl⟩, rfl⟩)

theorem projectedPoint_apply (x : Fin n → ℤ) :
    (projectedPoint B k x : E) = (flag B k)ᗮ.starProjection (evalInt B x) := rfl

/-- Enumerate the projected subgroup by the projected last columns.
Bijectivity here is on points of the subgroup, without multiplicities. -/
def suffixEquiv : (Fin (n-k) → ℤ) ≃+ projectedGroup (latticeGroup B) (flag B k) := by
  let f : (Fin (n-k) → ℤ) →+ projectedGroup (latticeGroup B) (flag B k) :=
    { toFun := fun u => projectedPoint B k (concat n (0 : Fin k → ℤ) u)
      map_zero' := by rw [concat_zero_zero, map_zero]
      map_add' := fun u v => by
        rw [← map_add, ← concat_add, zero_add] }
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro u v huv
    have he : (f u : E) = (f v : E) := congrArg Subtype.val huv
    have h := (project_evalInt_eq_iff B hB hk (concat n 0 u) (concat n 0 v)).mp
      he
    simpa only [suffixCoeffs_concat] using h
  · rintro ⟨_, _, ⟨x, rfl⟩, rfl⟩
    exact ⟨suffixCoeffs hk x, Subtype.ext
      ((project_evalInt_eq_iff B hB hk (concat n 0 (suffixCoeffs hk x)) x).mpr
        (suffixCoeffs_concat hk 0 _))⟩

theorem suffixEquiv_apply (u : Fin (n-k) → ℤ) :
    (suffixEquiv B hB hk u : E) =
      (flag B k)ᗮ.starProjection (evalInt B (concat n (0 : Fin k → ℤ) u)) := rfl

theorem suffixEquiv_single (j : Fin (n-k)) :
    (suffixEquiv B hB hk (Pi.single j 1) : E) =
      (flag B k)ᗮ.starProjection (column B (suffixIndex hk j)) := by
  rw [suffixEquiv_apply, concat_single_suffix hk, evalInt_single]

/-- The image coordinates are the integer combination of the projected
last columns, in their original order. -/
theorem suffixEquiv_sum (u : Fin (n-k) → ℤ) :
    (suffixEquiv B hB hk u : E) =
      ∑ j, u j • (flag B k)ᗮ.starProjection (column B (suffixIndex hk j)) := by
  simp_rw [integerExpansion (suffixEquiv B hB hk) u, suffixEquiv_single]

/-- Recover the suffix directly from any lattice coordinates of a lift. -/
@[simp] theorem suffixEquiv_symm_projectedPoint (x : Fin n → ℤ) :
    (suffixEquiv B hB hk).symm (projectedPoint B k x) = suffixCoeffs hk x := by
  apply (suffixEquiv B hB hk).injective
  rw [AddEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [projectedPoint_apply, suffixEquiv_apply, project_evalInt_eq_iff B hB hk,
    suffixCoeffs_concat]

end CVPRelease.ChartBasis
