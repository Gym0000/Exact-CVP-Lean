module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Normalized measure on the unit sphere -/

public section

namespace GDD.Sphere

open MeasureTheory Metric Set
open scoped ENNReal Pointwise RealInnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

@[simp] theorem norm_coe_sphere {E : Type*} [NormedAddCommGroup E] (x : UnitSphere E) :
    ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property

section Isometries

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The restriction of a linear isometry to unit spheres. -/
@[expose] def sphereMap (f : E ≃ₗᵢ[ℝ] F) (x : UnitSphere E) : UnitSphere F :=
  ⟨f x, mem_sphere_zero_iff_norm.mpr (by simp)⟩

@[simp] theorem coe_sphereMap (f : E ≃ₗᵢ[ℝ] F) (x : UnitSphere E) :
    (sphereMap f x : F) = f x := rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

theorem measurable_sphereMap (f : E ≃ₗᵢ[ℝ] F) : Measurable (sphereMap f) :=
  (f.continuous.measurable.comp measurable_subtype_coe).subtype_mk

end Isometries

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]

/-- The cone measure obtained by normalizing the surface measure of an inner product space. -/
noncomputable def uniform (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] : Measure (UnitSphere E) :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

/-- The probability measure on the unit sphere in `ℝ^d`, for `0 < d`. -/
@[expose] noncomputable def sigma (d : ℕ) : Measure (UnitSphere (Space d)) := uniform (Space d)

instance [Nontrivial E] : IsProbabilityMeasure (uniform E) where
  measure_univ := by
    have h₀ : (volume : Measure E).toSphere univ ≠ 0 :=
      Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero volume)
    have h₁ : (volume : Measure E).toSphere univ ≠ ∞ := measure_ne_top _ _
    rw [uniform, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h₀ h₁]

theorem sigma_isProbabilityMeasure {d : ℕ} (hd : 0 < d) : IsProbabilityMeasure (sigma d) := by
  have : Nontrivial (Space d) := (Module.finrank_pos_iff (R := ℝ)).mp (by simpa using hd)
  exact inferInstanceAs (IsProbabilityMeasure (uniform (Space d)))

@[simp] theorem sigma_zero : sigma 0 = 0 := by
  have h : (volume : Measure (Space 0)).toSphere = 0 :=
    (Measure.toSphere_eq_zero_iff_finrank volume).mpr (by simp)
  simp [sigma, uniform, h]

theorem uniform_apply_cone [Nontrivial E] {s : Set (UnitSphere E)} (hs : MeasurableSet s) :
    uniform E s = (volume (ball (0 : E) 1))⁻¹ *
      volume (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  have h₀ : (Module.finrank ℝ E : ℝ≥0∞) ≠ 0 := by simp [Module.finrank_pos.ne']
  have h₁ := ENNReal.natCast_ne_top (Module.finrank ℝ E)
  rw [uniform, smul_apply, smul_eq_mul, Measure.toSphere_apply_univ,
    Measure.toSphere_apply' _ hs, ENNReal.mul_inv (Or.inl h₀) (Or.inl h₁),
    mul_comm ((Module.finrank ℝ E : ℝ≥0∞)⁻¹), mul_assoc,
    ← mul_assoc ((Module.finrank ℝ E : ℝ≥0∞)⁻¹), ENNReal.inv_mul_cancel h₀ h₁, one_mul]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] in
private theorem preimage_cone (f : E ≃ₗᵢ[ℝ] F) (s : Set (UnitSphere F)) :
    f ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) =
      Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereMap f ⁻¹' s)) := by
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, h⟩
    let z : UnitSphere E := sphereMap f.symm y
    have hz : sphereMap f z = y := Subtype.ext (by simp [z])
    exact ⟨r, hr, z, ⟨z, by simpa only [mem_preimage, hz] using hy, rfl⟩,
      f.injective (by simpa [map_smul, z] using h)⟩
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨r, hr, f y, ⟨sphereMap f y, hy, rfl⟩, (map_smul f r (y : E)).symm⟩

omit [FiniteDimensional ℝ E] in
theorem measurableSet_cone {s : Set (UnitSphere E)} (hs : MeasurableSet s) :
    MeasurableSet (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  have h := ((MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl).comp
    (homeomorphUnitSphereProd E).symm.measurableEmbedding).measurableSet_image.mpr
    (hs.prod (measurableSet_Iio (a := (⟨1, one_pos⟩ : Ioi (0 : ℝ)))))
  convert h using 1
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨(y, ⟨r, hr.1⟩), ⟨hy, hr.2⟩, by simp⟩
  · rintro ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩
    exact ⟨r, ⟨r.property, hr⟩, y, ⟨y, hy, rfl⟩, by simp⟩

theorem measurePreserving_uniform (f : E ≃ₗᵢ[ℝ] F) :
    MeasurePreserving (sphereMap f) (uniform E) (uniform F) := by
  refine ⟨measurable_sphereMap f, ?_⟩
  have hp := f.measurePreserving
  have hm (s : Set (UnitSphere F)) (hs : MeasurableSet s) :
      (volume : Measure E).toSphere (sphereMap f ⁻¹' s) = (volume : Measure F).toSphere s := by
    rw [Measure.toSphere_apply' _ (measurable_sphereMap f hs), Measure.toSphere_apply' _ hs,
      f.toLinearEquiv.finrank_eq, ← preimage_cone f, ← Measure.map_apply hp.measurable
      (measurableSet_cone hs), hp.map_eq]
  ext s hs
  rw [Measure.map_apply (measurable_sphereMap f) hs, uniform, uniform,
    smul_apply, smul_apply, ← hm univ MeasurableSet.univ,
    preimage_univ, hm s hs]

theorem measurePreserving_sigma {d : ℕ} (f : Space d ≃ₗᵢ[ℝ] Space d) :
    MeasurePreserving (sphereMap f) (sigma d) (sigma d) := measurePreserving_uniform f

/-- Inner product of a point of the sphere with an ambient vector. -/
@[expose] def score (e : E) (x : UnitSphere E) : ℝ := ⟪(x : E), e⟫

omit [FiniteDimensional ℝ E] in
@[fun_prop] theorem measurable_score (e : E) : Measurable (score e) := by
  exact (continuous_subtype_val.inner continuous_const).measurable

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] in
@[simp] theorem score_sphereMap (f : E ≃ₗᵢ[ℝ] F) (e : E) (x : UnitSphere E) :
    score (f e) (sphereMap f x) = score e x := f.inner_map_map _ _

theorem uniform_map_score_isometry (f : E ≃ₗᵢ[ℝ] F) (e : E) :
    (uniform E).map (score e) = (uniform F).map (score (f e)) := by
  rw [← (measurePreserving_uniform f).map_eq,
    Measure.map_map (measurable_score _) (measurable_sphereMap f)]
  simp [Function.comp_def]

theorem uniform_map_score_of_norm_eq {a b : E} (h : ‖a‖ = ‖b‖) :
    (uniform E).map (score a) = (uniform E).map (score b) := by
  simpa only [Submodule.reflection_sub h] using
    uniform_map_score_isometry ((ℝ ∙ (a - b))ᗮ.reflection) a

/-- The unit direction of a nonzero vector. -/
@[expose] noncomputable def sphereDirection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (hx : x ≠ 0) : UnitSphere E :=
  ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by simp [norm_smul, norm_ne_zero_iff.mpr hx])⟩

theorem mem_cone_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set (UnitSphere E)} {x : E} :
    x ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' s) ↔ ∃ hx : x ≠ 0, ‖x‖ < 1 ∧ sphereDirection x hx ∈ s := by
  constructor
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    have hn : ‖r • (y : E)‖ = r := by simp [norm_smul, abs_of_pos hr.1]
    have hx : r • (y : E) ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne hr.1.ne')
    have hd : sphereDirection (r • (y : E)) hx = y := by
      apply Subtype.ext
      change ‖r • (y : E)‖⁻¹ • (r • (y : E)) = (y : E)
      rw [hn, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul]
    refine ⟨hx, ?_, ?_⟩
    · change ‖r • (y : E)‖ < 1
      rw [hn]
      exact hr.2
    · change sphereDirection (r • (y : E)) hx ∈ s
      rw [hd]
      exact hy
  · rintro ⟨hx, hball, hs⟩
    have hn := norm_pos_iff.mpr hx
    refine ⟨‖x‖, ⟨hn, hball⟩, sphereDirection x hx, ⟨_, hs, rfl⟩, ?_⟩
    change ‖x‖ • ‖x‖⁻¹ • x = x
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

/-- The score law can be evaluated using ordinary volume in the open unit ball. -/
theorem uniform_map_score_apply [Nontrivial E] (e : E) {s : Set ℝ} (hs : MeasurableSet s) :
    (uniform E).map (score e) s = (volume (ball (0 : E) 1))⁻¹ *
      volume {x : E | ‖x‖ < 1 ∧ ⟪x, e⟫ / ‖x‖ ∈ s} := by
  rw [Measure.map_apply (measurable_score e) hs, uniform_apply_cone (measurable_score e hs)]
  congr 1
  have hcone : Ioo (0 : ℝ) 1 • (Subtype.val '' (score e ⁻¹' s)) =
      {x : E | ‖x‖ < 1 ∧ ⟪x, e⟫ / ‖x‖ ∈ s} \ {0} := by
    ext x
    rw [mem_cone_iff]
    constructor
    · rintro ⟨hx, hball, hy⟩
      change ⟪‖x‖⁻¹ • x, e⟫ ∈ s at hy
      exact ⟨⟨hball, by simpa [real_inner_smul_left, div_eq_inv_mul] using hy⟩, hx⟩
    · rintro ⟨⟨hx, hsx⟩, hne⟩
      refine ⟨hne, hx, ?_⟩
      change ⟪‖x‖⁻¹ • x, e⟫ ∈ s
      simpa [real_inner_smul_left, div_eq_inv_mul] using hsx
  rw [hcone, measure_sdiff_null (measure_singleton (0 : E))]

end GDD.Sphere
