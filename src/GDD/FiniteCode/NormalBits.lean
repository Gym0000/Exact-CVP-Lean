module

public import GDD.FiniteCode.Normal
public import Mathlib.Probability.UniformOn
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Function.Floor

/-! # Inverse-CDF coupling with independent bounded bit prefixes -/

public section

namespace GDD.FiniteCode

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Real

/-- The standard normal probability integral transform, with an exact Lebesgue marginal. -/
theorem normal_cdf_uniform :
    MeasurePreserving (cdf (gaussianReal 0 1) : ℝ → ℝ) (gaussianReal 0 1)
      (volume.restrict (Ioo 0 1)) := by
  let F : ℝ → ℝ := cdf (gaussianReal 0 1)
  have hF : Measurable F := normal_cdf_continuous.measurable
  refine ⟨hF, Measure.ext_of_Iic _ _ fun u ↦ ?_⟩
  rw [Measure.map_apply hF measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  by_cases h₀ : u ≤ 0
  · have hpre : F ⁻¹' Iic u = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun x hx ↦ (not_le_of_gt ((normal_cdf_mem x).1.trans_le' h₀)) hx
    have hint : Iic u ∩ Ioo (0 : ℝ) 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun _ h ↦ (not_le_of_gt (h.2.1.trans_le' h₀)) h.1
    rw [hpre, hint, measure_empty, measure_empty]
  by_cases h₁ : 1 ≤ u
  · have hpre : F ⁻¹' Iic u = univ := by
      apply eq_univ_of_forall
      exact fun x ↦ (normal_cdf_mem x).2.le.trans h₁
    have hint : Iic u ∩ Ioo (0 : ℝ) 1 = Ioo 0 1 :=
      inter_eq_right.mpr fun _ hx ↦ hx.2.le.trans h₁
    rw [hpre, hint, measure_univ, Real.volume_Ioo]
    norm_num
  obtain ⟨q, hq⟩ := exists_normal_quantile ⟨lt_of_not_ge h₀, lt_of_not_ge h₁⟩
  have hpre : F ⁻¹' Iic u = Iic q := by
    ext x
    change F x ≤ u ↔ x ≤ q
    rw [← hq]
    exact normal_cdf_strictMono.le_iff_le
  have hint : Iic u ∩ Ioo (0 : ℝ) 1 = Ioc 0 u := by
    ext x
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans_lt (lt_of_not_ge h₁)⟩⟩
  rw [hpre, hint, ← ofReal_cdf, hq, Real.volume_Ioc, sub_zero]

/-- The prefix label for the consecutive equal-width dyadic cells in `(0,1)`. -/
@[expose] noncomputable def normalPrefix (l : ℕ) (x : ℝ) : Fin (2 ^ l) :=
  ⟨⌊((2 ^ l : ℕ) : ℝ) * cdf (gaussianReal 0 1) x⌋₊, by
    have hN : 0 < ((2 ^ l : ℕ) : ℝ) := by positivity
    apply (Nat.floor_lt (mul_nonneg hN.le (cdf_nonneg _ _))).2
    simpa only [mul_one] using mul_lt_mul_of_pos_left (normal_cdf_mem x).2 hN⟩

/-- A dyadic cell of the uniform CDF coordinate, including the left endpoint. -/
@[expose] noncomputable def prefixCell {l : ℕ} (k : Fin (2 ^ l)) : Set ℝ :=
  Ico ((k : ℝ) / ((2 ^ l : ℕ) : ℝ)) (((k : ℝ) + 1) / ((2 ^ l : ℕ) : ℝ))

theorem normalPrefix_eq {l : ℕ} {k : Fin (2 ^ l)} {x : ℝ} :
    normalPrefix l x = k ↔ cdf (gaussianReal 0 1) x ∈ prefixCell k := by
  have hN : 0 < ((2 ^ l : ℕ) : ℝ) := by positivity
  rw [Fin.ext_iff]
  change ⌊((2 ^ l : ℕ) : ℝ) * cdf (gaussianReal 0 1) x⌋₊ = k.val ↔ _
  rw [Nat.floor_eq_iff (mul_nonneg hN.le (cdf_nonneg _ _))]
  unfold prefixCell
  rw [mem_Ico, div_le_iff₀ hN, lt_div_iff₀ hN, mul_comm (cdf (gaussianReal 0 1) x)]

@[fun_prop] theorem measurable_normalPrefix (l : ℕ) : Measurable (normalPrefix l) := by
  apply measurable_to_countable'
  intro k
  simpa only [preimage, mem_singleton_iff, normalPrefix_eq, prefixCell] using
    normal_cdf_continuous.measurable (measurableSet_Ico (a := (k : ℝ) / ((2 ^ l : ℕ) : ℝ))
      (b := ((k : ℝ) + 1) / ((2 ^ l : ℕ) : ℝ)))

/-- A single prefix is exactly a uniform label of cardinality `2 ^ l`. -/
theorem normalPrefix_uniform (l : ℕ) :
    MeasurePreserving (normalPrefix l) (gaussianReal 0 1) (uniformOn univ) := by
  refine ⟨measurable_normalPrefix l, Measure.ext_of_singleton fun k ↦ ?_⟩
  rw [Measure.map_apply (measurable_normalPrefix l) (measurableSet_singleton k),
    uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
  have hpre : normalPrefix l ⁻¹' {k} = (cdf (gaussianReal 0 1) : ℝ → ℝ) ⁻¹' prefixCell k := by
    ext x
    exact (mem_singleton_iff.trans normalPrefix_eq)
  have hcell : MeasurableSet (prefixCell k) := measurableSet_Ico
  rw [hpre, normal_cdf_uniform.measure_preimage hcell.nullMeasurableSet,
    Measure.restrict_apply hcell]
  have hn : 0 < ((2 ^ l : ℕ) : ℝ) := by positivity
  have hk : (k : ℝ) + 1 ≤ ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt k.isLt)
  have hsub : prefixCell k ⊆ Ico 0 1 := by
    intro x hx
    exact ⟨(by positivity : 0 ≤ (k : ℝ) / ((2 ^ l : ℕ) : ℝ)).trans hx.1,
      hx.2.trans_le ((div_le_iff₀ hn).2 (by simpa using hk))⟩
  have hinter : prefixCell k ∩ Ioo (0 : ℝ) 1 = prefixCell k \ {0} := by
    ext x
    constructor
    · exact fun hx ↦ ⟨hx.1, fun h ↦ hx.2.1.ne' (mem_singleton_iff.mp h)⟩
    · intro hx
      have hs := hsub hx.1
      exact ⟨hx.1, lt_of_le_of_ne hs.1 (fun h ↦ hx.2 (mem_singleton_iff.mpr h.symm)), hs.2⟩
  rw [hinter, measure_sdiff_null (measure_singleton 0), prefixCell, Real.volume_Ico,
    ← sub_div, add_sub_cancel_left, ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_one]
  norm_cast

/-- The ordinary little-endian encoding of independent uniform bits gives
exactly the uniform label law used by the inverse-CDF coupling. -/
theorem fairBits_prefix_uniform (l : ℕ) :
    MeasurePreserving (finFunctionFinEquiv (m := 2) (n := l))
      (Measure.pi fun _ : Fin l ↦ uniformOn (univ : Set (Fin 2)))
      (uniformOn (univ : Set (Fin (2 ^ l)))) := by
  let e := finFunctionFinEquiv (m := 2) (n := l)
  have hm : Measurable e := measurable_of_countable _
  refine ⟨hm, Measure.ext_of_singleton fun k ↦ ?_⟩
  have hpre : e ⁻¹' {k} = {e.symm k} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff]
    exact e.eq_symm_apply.symm
  rw [Measure.map_apply hm (measurableSet_singleton k), hpre]
  rw [← uniformOn_pi, Set.pi_univ]
  simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, Fintype.card_fun]

/-- Prefixes for independent ideal normal coordinates have the independent
uniform law. In particular each coordinate requires exactly `l` fair bits. -/
theorem normalPrefixes_uniform {ι : Type*} [Fintype ι] (l : ℕ) :
    MeasurePreserving (fun x : ι → ℝ ↦ fun i ↦ normalPrefix l (x i))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1)
      (Measure.pi fun _ : ι ↦ uniformOn (univ : Set (Fin (2 ^ l)))) :=
  measurePreserving_pi _ _ fun _ ↦ normalPrefix_uniform l

/-- On a closed accepted cell the entire uniform-coordinate interval lies
inside the prescribed guard. -/
@[expose] def prefixAccepted {l : ℕ} (ρ : ℝ) (k : Fin (2 ^ l)) : Prop :=
  ρ ≤ (k : ℝ) / ((2 ^ l : ℕ) : ℝ) ∧ ((k : ℝ) + 1) / ((2 ^ l : ℕ) : ℝ) ≤ 1 - ρ

/-- Away from the two end intervals, the entire dyadic cell passes the guard. -/
theorem prefixAccepted_of_interior {l : ℕ} {ρ x : ℝ}
    (hwidth : (((2 ^ l : ℕ) : ℝ))⁻¹ ≤ ρ)
    (hx : cdf (gaussianReal 0 1) x ∈ Icc (2 * ρ) (1 - 2 * ρ)) :
    prefixAccepted ρ (normalPrefix l x) := by
  let k := normalPrefix l x
  let N : ℝ := ((2 ^ l : ℕ) : ℝ)
  have hn : 0 < N := by dsimp [N]; positivity
  have hc := (normalPrefix_eq (k := k)).1 rfl
  change (k : ℝ) / N ≤ cdf (gaussianReal 0 1) x ∧
    cdf (gaussianReal 0 1) x < ((k : ℝ) + 1) / N at hc
  change ρ ≤ (k : ℝ) / N ∧ ((k : ℝ) + 1) / N ≤ 1 - ρ
  change N⁻¹ ≤ ρ at hwidth
  rw [add_div, one_div] at hc ⊢
  constructor
  · linarith [hx.1, hc.2]
  · linarith [hx.2, hc.1]

/-- The excluded uniform end intervals have combined mass at most `4ρ`. -/
theorem normal_uniform_loss_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₄ : 4 * ρ ≤ 1) :
    (gaussianReal 0 1).real
        {x | cdf (gaussianReal 0 1) x ∉ Icc (2 * ρ) (1 - 2 * ρ)} ≤ 4 * ρ := by
  have hc : MeasurableSet (Icc (2 * ρ) (1 - 2 * ρ)) := measurableSet_Icc
  have hset : (Icc (2 * ρ) (1 - 2 * ρ))ᶜ ∩ Ioo 0 1 =
      Ioo 0 (2 * ρ) ∪ Ioo (1 - 2 * ρ) 1 := by
    ext u
    simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_Ioo, mem_union, not_and_or, not_le]
    constructor
    · rintro ⟨h | h, hu₀, hu₁⟩
      · exact Or.inl ⟨hu₀, h⟩
      · exact Or.inr ⟨h, hu₁⟩
    · rintro (⟨hu₀, hu₂⟩ | ⟨hu₃, hu₁⟩)
      · exact ⟨Or.inl hu₂, hu₀, by linarith⟩
      · exact ⟨Or.inr hu₃, by linarith, hu₁⟩
  change (gaussianReal 0 1).real
    ((cdf (gaussianReal 0 1) : ℝ → ℝ) ⁻¹' (Icc (2 * ρ) (1 - 2 * ρ))ᶜ) ≤ _
  rw [measureReal_def, normal_cdf_uniform.measure_preimage hc.compl.nullMeasurableSet,
    Measure.restrict_apply hc.compl, hset, ← measureReal_def]
  refine (measureReal_union_le _ _).trans ?_
  simp only [measureReal_def, Real.volume_Ioo, sub_zero]
  rw [show 1 - (1 - 2 * ρ) = 2 * ρ by ring, ENNReal.toReal_ofReal (by positivity)]
  ring_nf
  exact le_rfl

/-- The truncated quantile decodes a prefix to a point of `[-T,T]`.
An interior midpoint is specified by the standard normal CDF. -/
@[expose] noncomputable def normalMidpoint (T : ℝ) {l : ℕ} (k : Fin (2 ^ l)) : ℝ :=
  let u : ℝ := ((k : ℝ) + 1 / 2) / ((2 ^ l : ℕ) : ℝ)
  have hu : u ∈ Ioo 0 1 := by
    have hn : 0 < ((2 ^ l : ℕ) : ℝ) := by positivity
    have hk : (k : ℝ) + 1 ≤ ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt k.isLt)
    exact ⟨by dsimp [u]; positivity, (div_lt_iff₀ hn).2 (by linarith)⟩
  max (-T) (min T (exists_normal_quantile hu).choose)

/-- Round to the nearest point on the grid with step `h`. -/
@[expose] noncomputable def roundGrid (h x : ℝ) : ℝ :=
  h * (⌊x / h + 1 / 2⌋ : ℤ)

theorem roundGrid_error {h : ℝ} (hh : 0 < h) (x : ℝ) :
    |roundGrid h x - x| ≤ h / 2 := by
  let z : ℝ := x / h + 1 / 2
  have ha := Int.floor_le z
  have hb := (Int.lt_floor_add_one z).le
  change |h * (⌊z⌋ : ℝ) - x| ≤ h / 2
  have hz : h * z = x + h / 2 := by dsimp [z]; field_simp
  have h₁ := mul_le_mul_of_nonneg_left ha hh.le
  have h₂ := mul_le_mul_of_nonneg_left hb hh.le
  rw [hz] at h₁ h₂
  apply abs_le.mpr
  constructor <;> linarith

/-- Grid-rounded truncated inverse-CDF output for a bounded prefix. -/
@[expose] noncomputable def normalDecode (T h : ℝ) {l : ℕ} (k : Fin (2 ^ l)) : ℝ :=
  roundGrid h (normalMidpoint T k)

private theorem normalMidpoint_close {T : ℝ} {l : ℕ} {x : ℝ} (hx : |x| ≤ T)
    (k : Fin (2 ^ l)) (hk : cdf (gaussianReal 0 1) x ∈ prefixCell k) :
    |normalMidpoint T k - x| * normalDensityFloor T ≤ (((2 ^ l : ℕ) : ℝ))⁻¹ := by
  let F : ℝ → ℝ := cdf (gaussianReal 0 1)
  let N : ℝ := ((2 ^ l : ℕ) : ℝ)
  let u : ℝ := ((k : ℝ) + 1 / 2) / N
  let q := normalMidpoint T k
  have hn : 0 < N := by dsimp [N]; positivity
  have hu : u ∈ Ioo 0 1 := by
    have h : (k : ℝ) + 1 ≤ N := by
      dsimp only [N]
      exact_mod_cast (Nat.succ_le_of_lt k.isLt)
    exact ⟨by dsimp [u]; positivity, (div_lt_iff₀ hn).2 (by linarith)⟩
  let y := (exists_normal_quantile hu).choose
  have hy : F y = u := (exists_normal_quantile hu).choose_spec
  have hq : q = max (-T) (min T y) := rfl
  obtain ⟨hxl, hxr⟩ := abs_le.mp hx
  have hT : 0 ≤ T := (abs_nonneg x).trans hx
  have hql : -T ≤ q := hq ▸ le_max_left _ _
  have hqr : q ≤ T := hq ▸ max_le (by linarith) (min_le_left _ _)
  have hqa : |q| ≤ T := abs_le.mpr ⟨hql, hqr⟩
  have hwidth : F x - N⁻¹ ≤ u ∧ u ≤ F x + N⁻¹ := by
    change (k : ℝ) / N ≤ F x ∧ F x < ((k : ℝ) + 1) / N at hk
    dsimp only [u]
    rw [add_div, one_div] at hk
    rw [add_div, div_eq_mul_inv (1 / 2)]
    constructor <;> linarith [hk.1, hk.2]
  rcases le_total x q with h | h
  · have hf : F q ≤ F x + N⁻¹ := by
      exact (normal_cdf_strictMono.monotone (show max (-T) (min T y) ≤ max x y from
        max_le (hxl.trans (le_max_left x y)) ((min_le_right _ _).trans (le_max_right x y)))).trans
          (by change F (max x y) ≤ _
              rcases le_total x y with hxy | hyx
              · rw [max_eq_right hxy, hy]; exact hwidth.2
              · rw [max_eq_left hyx]; exact le_add_of_nonneg_right (inv_nonneg.mpr hn.le))
    change |q - x| * normalDensityFloor T ≤ N⁻¹
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [normal_cdf_sub_lower hx hqa h]
  · have hf : F x - N⁻¹ ≤ F q := by
      have hm : min x y ≤ q := by
        rw [hq]
        exact (le_min ((min_le_left _ _).trans hxr) (min_le_right _ _)).trans (le_max_right _ _)
      refine le_trans ?_ (normal_cdf_strictMono.monotone hm)
      change _ ≤ F (min x y)
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy]
        exact sub_le_self _ (inv_nonneg.mpr hn.le)
      · rw [min_eq_right hyx, hy]
        exact hwidth.1
    change |q - x| * normalDensityFloor T ≤ N⁻¹
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [normal_cdf_sub_lower hqa hx h]

/-- On the truncation interval the finite normal coordinate differs from its
ideal coordinate by at most one grid step. -/
theorem normalDecode_close {l : ℕ} {T h x : ℝ} (hh : 0 < h) (hx : |x| ≤ T)
    (hwidth : (((2 ^ l : ℕ) : ℝ))⁻¹ ≤ (h / 2) * normalDensityFloor T) :
    |normalDecode T h (normalPrefix l x) - x| ≤ h := by
  let k := normalPrefix l x
  let q := normalMidpoint T k
  have hq : |q - x| ≤ h / 2 :=
    le_of_mul_le_mul_right
      ((normalMidpoint_close hx k (normalPrefix_eq.mp rfl)).trans hwidth) (normalDensityFloor_pos T)
  have hr : |normalDecode T h k - q| ≤ h / 2 := roundGrid_error hh q
  exact (abs_sub_le (normalDecode T h k) q x).trans (by linarith)

/-- The joint event controlling all coordinates before normalization. -/
@[expose] def normalCoordinatesGood {ι : Type*} (T ρ : ℝ) : Set (ι → ℝ) :=
  {x | ∀ i, |x i| ≤ T ∧ cdf (gaussianReal 0 1) (x i) ∈ Icc (2 * ρ) (1 - 2 * ρ)}

/-- An independent Gaussian family and its independent uniform bit prefixes
can be sampled on the same space. With probability at least
`1 - D * (4 * ρ + 2 * exp (-T^2 / 2))` for `D = card ι`, the guard
passes and every decoded coordinate is within `h` of its ideal value. -/
theorem normalCoordinates_coupling {ι : Type*} [Fintype ι] {l : ℕ} {T ρ h : ℝ}
    (hT : 0 ≤ T) (hρ : 0 ≤ ρ) (hρ₄ : 4 * ρ ≤ 1) (hh : 0 < h)
    (hguard : (((2 ^ l : ℕ) : ℝ))⁻¹ ≤ ρ)
    (hwidth : (((2 ^ l : ℕ) : ℝ))⁻¹ ≤ (h / 2) * normalDensityFloor T) :
    let μ := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)
    MeasurePreserving (fun x : ι → ℝ ↦ fun i ↦ normalPrefix l (x i))
      μ (Measure.pi (fun _ : ι ↦ uniformOn (univ : Set (Fin (2 ^ l))))) ∧
    1 - (Fintype.card ι : ℝ) * (4 * ρ + 2 * Real.exp (-T ^ 2 / 2)) ≤
      μ.real (normalCoordinatesGood (ι := ι) T ρ) ∧
    (∀ x ∈ normalCoordinatesGood (ι := ι) T ρ, ∀ i,
      prefixAccepted ρ (normalPrefix l (x i)) ∧
        |normalDecode T h (normalPrefix l (x i)) - x i| ≤ h) := by
  intro μ
  let A : Set ℝ := {y | |y| ≤ T ∧ cdf (gaussianReal 0 1) y ∈ Icc (2 * ρ) (1 - 2 * ρ)}
  have hA : MeasurableSet A := (measurableSet_le continuous_abs.measurable measurable_const).inter
    (normal_cdf_continuous.measurable measurableSet_Icc)
  have hG : normalCoordinatesGood (ι := ι) T ρ = ⋂ i, (fun x ↦ x i) ⁻¹' A := by
    ext x
    simp only [normalCoordinatesGood, mem_ofPred_eq, mem_iInter, mem_preimage, A]
  refine ⟨normalPrefixes_uniform l, ?_, ?_⟩
  · have hg : MeasurableSet (normalCoordinatesGood (ι := ι) T ρ) := by
      rw [hG]
      exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i hA
    have hsub : μ.real (normalCoordinatesGood (ι := ι) T ρ)ᶜ ≤
        (Fintype.card ι : ℝ) * (4 * ρ + 2 * Real.exp (-T ^ 2 / 2)) := by
      rw [hG, compl_iInter]
      refine (measureReal_iUnion_fintype_le _).trans ?_
      have ha : (gaussianReal 0 1).real Aᶜ ≤ 4 * ρ + 2 * Real.exp (-T ^ 2 / 2) := by
        have hcomp : Aᶜ =
            {x | cdf (gaussianReal 0 1) x ∉ Icc (2 * ρ) (1 - 2 * ρ)} ∪ {x | T < |x|} := by
          ext x
          simp only [A, mem_compl_iff, mem_ofPred_eq, mem_union, not_and_or, not_le, or_comm]
        rw [hcomp]
        exact (measureReal_union_le _ _).trans
          (add_le_add (normal_uniform_loss_le hρ hρ₄) (normal_tail_le hT))
      calc
        _ ≤ ∑ _ : ι, (4 * ρ + 2 * Real.exp (-T ^ 2 / 2)) := by
          apply Finset.sum_le_sum
          intro i _
          rw [← preimage_compl, measureReal_def, (measurePreserving_eval _ i).measure_preimage
            hA.compl.nullMeasurableSet, ← measureReal_def]
          exact ha
        _ = _ := by simp [mul_add]
    rw [probReal_compl_eq_one_sub hg] at hsub
    linarith
  · intro x hx i
    exact ⟨prefixAccepted_of_interior hguard (hx i).2, normalDecode_close hh (hx i).1 hwidth⟩

end GDD.FiniteCode
