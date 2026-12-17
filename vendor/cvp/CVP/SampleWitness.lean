module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Pi

/-!
# Failure with a small sample witness

First fix the set of positions and reveal only its values. The excluded
set may depend on everything revealed there. The remaining coordinates
stay independent, without conditioning on the algorithm's selected row.
This also permits an explicit rejection symbol in the sample alphabet.
-/

@[expose] public section
namespace CVP.SampleWitness
open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ} {X : Fin T → Ω → α}

def reveal (X : Fin T → Ω → α) (s : Finset (Fin T)) (ω : Ω) (i : s) := X i.val ω

/-- Once the excluded set has been fixed, no other coordinate hits it. -/
theorem misses (ind : iIndepFun X μ) (meas : ∀ i, Measurable (X i))
    (s : Finset (Fin T)) (A : Set α) (p : ℝ≥0∞)
    (h : ∀ i ∈ s, p ≤ μ (X i ⁻¹' A)) :
    μ {ω | ∀ i ∈ s, X i ω ∉ A} ≤ (1-p)^s.card := by
  have ha := (Set.to_countable A).measurableSet
  have eq : {ω | ∀ i ∈ s, X i ω ∉ A} = ⋂ i ∈ s, X i ⁻¹' Aᶜ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq]
  rw [eq, ind.measure_inter_preimage_eq_mul s (sets := fun _ => Aᶜ) (fun _ _ => ha.compl)]
  refine (Finset.prod_le_prod (g := fun _ => 1-p) ?_).trans_eq (Finset.prod_const _)
  intro i hi
  rw [Set.preimage_compl, measure_compl (meas i ha) (measure_ne_top μ _), measure_univ]
  exact tsub_le_tsub_left (h i hi) _

/-- For fixed positions the bad event is tested using only those
positions to construct the excluded set. No bound is required on a
value tuple unless it actually generates a large excluded set. -/
def BadAt (μ : Measure Ω) (X : Fin T → Ω → α) (p : ℝ≥0∞)
    (s : Finset (Fin T)) (excluded : (s → α) → Set α) : Set Ω :=
  {ω | let A := excluded (reveal X s ω)
       (∀ i ∈ sᶜ, p ≤ μ (X i ⁻¹' A)) ∧ (∀ i ∈ sᶜ, X i ω ∉ A)}

theorem fixed_positions (ind : iIndepFun X μ) (meas : ∀ i, Measurable (X i))
    (s : Finset (Fin T)) (excluded : (s → α) → Set α) (p : ℝ≥0∞) :
    μ (BadAt μ X p s excluded) ≤ (1-p)^(T-s.card) := by
  classical
  let F := fun y : s → α => reveal X s ⁻¹' {y}
  let H := fun y : s → α => ∀ i ∈ sᶜ, p ≤ μ (X i ⁻¹' excluded y)
  let G := fun y => F y ∩ {ω | H y ∧ ∀ i ∈ sᶜ, X i ω ∉ excluded y}
  have sub : BadAt μ X p s excluded ⊆ ⋃ y, G y := by
    intro ω h
    exact Set.mem_iUnion.mpr ⟨reveal X s ω, rfl, h⟩
  have total : (∑' y, μ (F y)) = 1 := by
    have pair : Pairwise (Function.onFun Disjoint F) := by
      intro x y ne
      exact Set.disjoint_left.mpr fun _ hx hy => ne
        (Eq.trans (show _ = x from hx).symm (show _ = y from hy))
    have hmeas : Measurable (reveal X s) := Measurable.of_eval fun i => meas i.val
    rw [← measure_iUnion pair (fun i => hmeas (measurableSet_singleton i))]
    have all : (⋃ i, F i) = Set.univ :=
      Set.eq_univ_of_forall fun ω => Set.mem_iUnion.mpr ⟨reveal X s ω, rfl⟩
    rw [all, measure_univ]
  have each (y : s → α) : μ (G y) ≤ μ (F y) * (1-p)^(T-s.card) := by
    by_cases hy : H y
    · let D : Set (↥(sᶜ) → α) := {v | ∀ i, v i ∉ excluded y}
      have eq : reveal X sᶜ ⁻¹' D = {ω | ∀ i ∈ sᶜ, X i ω ∉ excluded y} := by
        ext ω
        exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.property⟩
      have factor : μ (F y ∩ (reveal X sᶜ ⁻¹' D)) =
          μ (F y) * μ (reveal X sᶜ ⁻¹' D) :=
        (ind.indepFun_finset s sᶜ disjoint_compl_right meas).measure_inter_preimage_eq_mul
          _ D (measurableSet_singleton y) (Set.to_countable D).measurableSet
      rw [eq] at factor
      have bound := misses ind meas sᶜ (excluded y) p hy
      rw [Finset.card_compl, Fintype.card_fin] at bound
      exact (measure_mono (show G y ⊆ F y ∩ {ω | ∀ i ∈ sᶜ, X i ω ∉ excluded y}
        from fun _ h => ⟨h.1, h.2.2⟩)).trans (factor.trans_le (mul_le_mul_right bound _))
    · have emp : G y = ∅ := Set.eq_empty_of_forall_notMem (fun _ h => hy h.2.1)
      rw [emp, measure_empty]
      exact zero_le
  refine (measure_mono sub).trans ((measure_iUnion_le G).trans ?_)
  exact (tsum_le_tsum (f := fun y => μ (G y)) (g := fun y => μ (F y) * (1-p)^(T-s.card)) each).trans_eq (by rw [ENNReal.tsum_mul_right, total, one_mul])

/-- The union runs over position sets and not over all possible sample
values. This is the exact binomial sum, even when the cap exceeds T. -/
theorem failure_bound (ind : iIndepFun X μ) (meas : ∀ i, Measurable (X i))
    (excluded : (s : Finset (Fin T)) → (s → α) → Set α) (p : ℝ≥0∞) (k : ℕ)
    (failure : Set Ω)
    (witness : ∀ ω ∈ failure, ∃ s : Finset (Fin T), s.card ≤ k ∧
      ω ∈ BadAt μ X p s (excluded s)) :
    μ failure ≤ ∑ j ∈ Finset.range (k+1), (T.choose j : ℝ≥0∞) * (1-p)^(T-j) := by
  let G := fun s => BadAt μ X p s (excluded s)
  let family := fun j => (Finset.univ : Finset (Fin T)).powersetCard j
  have sub : failure ⊆ ⋃ j ∈ Finset.range (k+1), ⋃ s ∈ family j, G s := by
    intro ω hw
    obtain ⟨s, le, h⟩ := witness ω hw
    exact Set.mem_iUnion₂.mpr ⟨s.card, Finset.mem_range.mpr (by omega),
      Set.mem_iUnion₂.mpr ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, h⟩⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun j _ => (measure_biUnion_finset_le _ _).trans ?_))
  refine (Finset.sum_le_sum (g := fun _ => (1-p)^(T-j)) ?_).trans_eq ?_
  · intro s h
    rw [← (Finset.mem_powersetCard.mp h).2]
    exact fixed_positions ind meas s _ p
  · rw [Finset.sum_const, nsmul_eq_mul]
    simp only [family, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

section Span
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Spanning does not depend on the order of the revealed positions. -/
def outside {ι : Type*} (val : α → V) (sample : ι → α) : Set α :=
  {x | val x ∉ Submodule.span ℝ (Set.range (val ∘ sample))}

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] in
/-- The samples determining the space can be picked by their positions,
even when identical values occur many times. -/
theorem span_positions (val : α → V) (y : Fin T → α) :
    ∃ s : Finset (Fin T), s.card ≤ Module.finrank ℝ V ∧
      outside val (fun i : s => y i.val) = outside val y := by
  classical
  let v := val ∘ y
  obtain ⟨ι, f, inj, sp, li⟩ := exists_linearIndependent' ℝ v
  let _ : Finite ι := Finite.of_injective f inj
  let _ : Fintype ι := Fintype.ofFinite ι
  let s := Finset.univ.image f
  have size : s.card ≤ Module.finrank ℝ V :=
    Finset.card_image_le.trans ((Finset.card_univ).le.trans li.fintype_card_le_finrank)
  have range_eq : Set.range (val ∘ fun i : s => y i.val) = Set.range (v ∘ f) := by
    ext x
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨f j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩, rfl⟩
  refine ⟨s, size, ?_⟩
  unfold outside
  rw [range_eq, sp]

/-- The rank application of (4). For a rectangular basis V may be the
column subspace itself, of dimension n. Rejections are mapped to zero;
they can never be counted as new directions. -/
theorem missed_span (ind : iIndepFun X μ) (meas : ∀ i, Measurable (X i))
    (val : α → V) (p : ℝ≥0∞) :
    μ {ω | ∀ i, p ≤ μ (X i ⁻¹' outside val (fun j => X j ω))} ≤
      ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
        (T.choose j : ℝ≥0∞) * (1-p)^(T-j) := by
  apply failure_bound ind meas (fun _ => outside val) p
  intro ω h
  obtain ⟨s, size, eq⟩ := span_positions val (fun j => X j ω)
  refine ⟨s, size, ?_⟩
  change outside val (reveal X s ω) = _ at eq
  simp only [BadAt, Set.mem_ofPred_eq, eq]
  exact ⟨fun i _ => h i, fun i _ h' =>
    h' (Submodule.subset_span ⟨i, rfl⟩)⟩

end Span
end CVP.SampleWitness
