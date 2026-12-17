import ExactCVP.ReleaseShearGram

/-!
# The projected level and its translates

Using the same coefficients on the two sides changes a vector only within
the first block. This gives a pointwise projection identity and hence exact
equality of projected sets, even when projection has nontrivial fibers.
-/

noncomputable section
namespace CVPRelease.Shear

open CVP.BinaryFiber CVP.CircleKeys CVP.FlagBasis
open scoped Matrix InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d m : ℕ} (B : (Fin (15*d+m) → ℝ) →ₗ[ℝ] E) (M : Maps (15*d) m) (j : ℕ)

/-- The entire correction is in the integer prefix for integer coefficients. -/
theorem sub_mem_integerPrefix (z : Fin (15*d+m) → ℤ) :
    evalInt (transform B (T M j)) z - evalInt B z ∈ integerPrefix B (15*d) := by
  refine ⟨T M j *ᵥ z - z, ?_, ?_⟩
  · intro i hi
    cases i using Fin.addCases with
    | left i => exact (Nat.not_le_of_lt i.isLt hi).elim
    | right k => rw [Pi.sub_apply, mulVec_right, sub_self]
  · change evalInt B _ = transform B (T M j) (fun i => (z i : ℝ)) - evalInt B z
    rw [map_sub, transform_int]
    rfl

theorem column_sub_mem_flag (i : Fin (15*d+m)) :
    column (transform B (T M j)) i - column B i ∈ flag B (15*d) := by
  have left (l : Fin (15*d)) : column B (l.castAdd m) ∈ flag B (15*d) :=
    Submodule.subset_span ⟨l.castAdd m, l.isLt, rfl⟩
  cases i using Fin.addCases with
  | left l =>
    rw [column_left]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (left l)) (left l)
  | right k =>
    rw [column_right, add_sub_cancel_left]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (left l)

/-- The discrepancy is confined to the prefix even for real inputs. -/
theorem transform_sub_mem_flag (v : Fin (15*d+m) → ℝ) :
    transform B (T M j) v - B v ∈ flag B (15*d) := by
  rw [expand, expand B, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← smul_sub]
  exact Submodule.smul_mem _ _ (column_sub_mem_flag B M j i)

variable {k : ℕ}

/-- Above the cut, both real maps give the same point after projection. -/
theorem project_transform_apply (hk : 15*d ≤ k) (v : Fin (15*d+m) → ℝ) :
    project B k (transform B (T M j) v) = project B k (B v) :=
  project_eq_of_sub_mem B (flag_mono B hk (transform_sub_mem_flag B M j v))

theorem project_evalInt (hk : 15*d ≤ k) (z : Fin (15*d+m) → ℤ) :
    project B k (evalInt (transform B (T M j)) z) = project B k (evalInt B z) :=
  project_transform_apply B M j hk _

/-- Equality as sets of distinct points, with the same coefficient witnesses. -/
theorem project_lattice (hk : 15*d ≤ k) :
    project B k '' lattice (transform B (T M j)) = project B k '' lattice B := by
  apply Set.Subset.antisymm (Set.image_mono (lattice_subset B M j))
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  exact ⟨_, ⟨z, rfl⟩, project_evalInt B M j hk z⟩

theorem project_lattice_add (hk : 15*d ≤ k) (y : E) :
    (fun x => project B k (y + x)) '' lattice (transform B (T M j)) =
      (fun x => project B k (y + x)) '' lattice B := by
  simpa only [Set.image_image, map_add] using
    congrArg (Set.image (fun p => project B k y + p)) (project_lattice B M j hk)

theorem project_lattice_sub (hk : 15*d ≤ k) (y : E) :
    (fun x => project B k (x - y)) '' lattice (transform B (T M j)) =
      (fun x => project B k (x - y)) '' lattice B := by
  simpa only [Set.image_image, map_sub] using
    congrArg (Set.image (fun p => p - project B k y)) (project_lattice B M j hk)

/-- The shifted images agree also when each lattice uses its own prefix. -/
theorem project_shifted (hk : 15*d ≤ k) (y : E) :
    project (transform B (T M j)) k '' ((fun x => x - y) '' lattice (transform B (T M j))) =
      project B k '' ((fun x => x - y) '' lattice B) := by
  rw [project_transform, Set.image_image, Set.image_image, project_lattice_sub B M j hk]

/-- The same conclusion written directly with the level in coefficient space. -/
theorem project_level_add (hk : 15*d ≤ k) (y : E) :
    (fun z => project B k (y + evalInt B z)) '' (level (e d m) M j : Set _) =
      (fun x => project B k (y + x)) '' lattice B := by
  rw [← project_lattice_add B M j hk y, lattice_eq_level]
  exact (Set.image_image (fun x => project B k (y + x)) (evalInt B) _).symm

section RankGap

variable [FiniteDimensional ℝ E]

/-- Direct version for the projected sets used in the rank-gap estimates. -/
theorem projected_transform (hk : 15*d ≤ k) :
    CVP.RankGap.projected (latticeGroup (transform B (T M j))) (flag (transform B (T M j)) k) =
      CVP.RankGap.projected (latticeGroup B) (flag B k) := by
  rw [flag_transform]
  exact project_lattice B M j hk

theorem projected_level (hB : Function.Injective B) (hk : 15*d ≤ k) :
    CVP.RankGap.projected
        ((level ((coords B hB).trans (e d m)) M j).map (latticeGroup B).subtype) (flag B k) =
      CVP.RankGap.projected (latticeGroup B) (flag B k) := by
  rw [← latticeGroup_eq_level]
  exact project_lattice B M j hk

end RankGap
end CVPRelease.Shear
