import ExactCVP.ReleaseGPVChartBasis

/-!
# Gram–Schmidt in the chart's original order

The transport lemmas apply to every compatible Euclidean realization.
They preserve the actual vectors, so the norm test can also be checked
on an initial segment of a longer ambient basis.
-/

noncomputable section

namespace CVPRelease.GPVChart

open CVP.RankGap GDD.Sampling InnerProductSpace
open scoped InnerProductSpace NNReal

variable {d m : ℕ}

/-- Orthogonalization commutes with linear isometries, including inclusions
of subspaces. No independence or nonzero-vector hypothesis is needed. -/
theorem map_gramSchmidt {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (J : F →ₗᵢ[ℝ] H) (v : Fin d → F)
    (i : Fin d) : J (gramSchmidt ℝ v i) = gramSchmidt ℝ (J ∘ v) i := by
  apply wellFounded_lt.induction i
  intro i ih
  rw [gramSchmidt_def, gramSchmidt_def ℝ (J ∘ v), map_sub, map_sum, Function.comp_apply]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Submodule.starProjection_singleton, Submodule.starProjection_singleton,
    ← ih j (Finset.mem_Iio.mp hj), map_smul, J.inner_map_map, J.norm_map]

/-- A cut after index `i` cannot affect its Gram–Schmidt vector. -/
theorem gramSchmidt_prefix {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (v : Fin m → F) (h : d ≤ m) (i : Fin d) :
    gramSchmidt ℝ (v ∘ Fin.castLE h) i = gramSchmidt ℝ v (Fin.castLE h i) := by
  apply wellFounded_lt.induction i
  intro i ih
  rw [gramSchmidt_def, gramSchmidt_def ℝ v, Function.comp_apply]
  congr 1
  refine Finset.sum_bij (fun j _ => Fin.castLE h j) ?_ ?_ ?_ ?_
  · intro j hj
    have hji := Finset.mem_Iio.mp hj
    exact Finset.mem_Iio.mpr hji
  · exact fun _ _ _ _ he => Fin.castLE_injective h he
  · intro j hj
    have hj' : j.val < i.val := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
    exact ⟨⟨j.val, hj'.trans i.isLt⟩, Finset.mem_Iio.mpr hj', rfl⟩
  · intro j hj
    rw [ih j (Finset.mem_Iio.mp hj)]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K P : AddSubgroup E} {S : Submodule ℝ E}
    (a : Chart.Data K P S d) (I : S ≃ₗᵢ[ℝ] GDD.Lattice.E d)
    (B : GDD.Lattice.Basis d)

/-- Agreement on the integer tuples already determines each real column. -/
theorem compatible_column (h : Compatible a I B) (i : Fin d) :
    I (column a i) = B.realBasis i := by
  rw [column, h, B.point_eq_sum]
  simp [Pi.single_apply, ite_smul]

/-- Recover the ambient orthogonalized vector itself by the inverse isometry. -/
theorem gsVector_ambient (h : Compatible a I B) (i : Fin d) :
    (I.symm (gsVector B i) : E) = gramSchmidt ℝ (prefixVector a) i := by
  let J := S.subtypeₗᵢ.comp I.symm.toLinearIsometry
  have hJ : J ∘ B.realBasis = prefixVector a := by
    funext j
    change (I.symm (B.realBasis j) : E) = _
    rw [← compatible_column a I B h, I.symm_apply_apply]
    rfl
  rw [gsVector_eq, ← hJ]
  exact map_gramSchmidt J B.realBasis i

theorem norm_gsVector (h : Compatible a I B) (i : Fin d) :
    ‖gsVector B i‖ = ‖gramSchmidt ℝ (prefixVector a) i‖ := by
  rw [← gsVector_ambient a I B h]
  exact (I.symm.norm_map _).symm

/-- The maximum in the original ambient metric, with empty maximum zero. -/
def prefixMax : ℝ :=
  (Finset.univ.sup fun i : Fin d => ‖gramSchmidt ℝ (prefixVector a) i‖₊ : ℝ≥0)

theorem gsMax_eq_prefixMax (h : Compatible a I B) : gsMax B = prefixMax a := by
  rw [gsMax_eq_sup, prefixMax]
  apply congrArg (fun f : Fin d → ℝ≥0 => ((Finset.univ.sup f : ℝ≥0) : ℝ))
  funext i
  exact Subtype.ext (norm_gsVector a I B h i)

/-- The chart's intrinsic bound also controls the widths used by the scalar draws. -/
theorem gsWidth_ambient (h : Compatible a I B) (s : ℝ) (i : Fin d) :
    gsWidth B s i = s / ‖gramSchmidt ℝ (prefixVector a) i‖ := by
  rw [gsWidth_eq, norm_gsVector a I B h]

/-- If the chart lists an initial segment of a longer family, use the
Gram–Schmidt lengths from the full family, with exactly the same indices. -/
theorem norm_gsVector_of_prefix (h : Compatible a I B) (v : Fin m → E) (hd : d ≤ m)
    (hv : ∀ i, prefixVector a i = v (Fin.castLE hd i)) (i : Fin d) :
    ‖gsVector B i‖ = ‖gramSchmidt ℝ v (Fin.castLE hd i)‖ := by
  have he : prefixVector a = v ∘ Fin.castLE hd := funext hv
  rw [norm_gsVector a I B h, he, gramSchmidt_prefix]

/-- The chart provides both a compatible basis and exact length identities. -/
theorem exists_compatible_gs (hspan : Submodule.span ℝ (slice K S : Set E) = S)
    (hfin : Module.finrank ℝ S = d) :
    ∃ (J : S ≃ₗᵢ[ℝ] GDD.Lattice.E d) (C : GDD.Lattice.Basis d),
      Compatible a J C ∧ (∀ i, ‖gsVector C i‖ = ‖gramSchmidt ℝ (prefixVector a) i‖) ∧
        gsMax C = prefixMax a := by
  obtain ⟨J, C, h⟩ := exists_compatible a hspan hfin
  exact ⟨J, C, h, norm_gsVector a J C h, gsMax_eq_prefixMax a J C h⟩

end CVPRelease.GPVChart
