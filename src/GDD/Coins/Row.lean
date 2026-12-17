module

public import GDD.Coins.Key
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.Algebra.Field.ZMod

/-! The affine bit of a single row and its joint law on distinct keys. -/

open MeasureTheory Set Function
open scoped ENNReal BigOperators

public section

namespace GDD.Coins

/-- A row stores the bias at `none` and one coefficient at each `some k`. -/
abbrev RowSeed (K : ℕ) := Option (Fin K) → Fin 2

/-- The fair-bit measure, with values represented by `Fin 2`. -/
noncomputable def fairBit : Measure (Fin 2) := Measure.uniformOfFinset Finset.univ

@[simp] theorem fairBit_singleton (b : Fin 2) : fairBit {b} = (2 : ℝ≥0∞)⁻¹ := by
  simp [fairBit]

instance : IsProbabilityMeasure fairBit where
  measure_univ := by
    rw [fairBit, Measure.uniformOfFinset_apply]
    simp only [mem_univ, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- All `K + 1` entries in a row are independent fair bits. -/
noncomputable def rowSeedLaw (K : ℕ) : Measure (RowSeed K) := Measure.pi fun _ => fairBit

theorem rowSeedLaw_eq_pi (K : ℕ) : rowSeedLaw K = Measure.pi fun _ => fairBit := by
  rw [rowSeedLaw]

instance (K : ℕ) : IsProbabilityMeasure (rowSeedLaw K) := by
  rw [rowSeedLaw]
  infer_instance

/-- Evaluate the affine row in `ZMod 2` and return the binary digit. -/
@[expose] def rowBit {K : ℕ} (e : Fin K → ZMod 2) (r : RowSeed K) : Fin 2 :=
  let toField := ZMod.finEquiv 2
  toField.symm (toField (r none) + ∑ k, toField (r (some k)) * e k)

/-- The natural-number expression tested by the machine for one row. -/
theorem rowBit_val {K : ℕ} (e : Fin K → ZMod 2) (r : RowSeed K) :
    (rowBit e r).val = ((r none).val + ∑ k, (r (some k)).val * (e k).val) % 2 := by
  rw [rowBit]
  change ((ZMod.finEquiv 2) (r none) +
    ∑ k, (ZMod.finEquiv 2) (r (some k)) * e k).val = _
  have hb (k : Option (Fin K)) :
      ((r k).val : ZMod 2) = (ZMod.finEquiv 2) (r k) :=
    ZMod.natCast_zmod_val ((ZMod.finEquiv 2) (r k))
  rw [← ZMod.val_natCast]
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val, hb]

private theorem eq_uniform_of_singleton_eq {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ]
    (h : ∀ x y : α, μ {x} = μ {y}) : μ = Measure.uniformOfFinset Finset.univ := by
  apply Measure.ext_of_singleton
  intro x
  have hc : (Fintype.card α : ℝ≥0∞) ≠ 0 := by
    let : Nonempty α := ⟨x⟩
    exact_mod_cast Fintype.card_ne_zero
  have hs : μ {x} * (Fintype.card α : ℝ≥0∞) = 1 := by
    calc
      _ = ∑ y : α, μ {y} := by simp [h _ x, mul_comm]
      _ = 1 := by simp
  rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x)]
  rw [Finset.card_univ]
  apply (ENNReal.mul_left_inj hc (ENNReal.natCast_ne_top _)).mp
  rw [hs, ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _)]

private theorem rowSeedLaw_eq_uniform (K : ℕ) :
    rowSeedLaw K = Measure.uniformOfFinset Finset.univ := by
  apply eq_uniform_of_singleton_eq
  intro x y
  simp [rowSeedLaw]

private theorem pair_fair_eq_uniform :
    fairBit.prod fairBit = Measure.uniformOfFinset Finset.univ := by
  apply eq_uniform_of_singleton_eq
  intro x y
  rw [← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.prod_prod]
  simp

/-- Reindexing a finite uniform law by an equivalence preserves uniformity. -/
theorem map_uniform_equiv {α β : Type*} [Fintype α] [Fintype β] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (e : α ≃ β) :
    (Measure.uniformOfFinset Finset.univ).map e = Measure.uniformOfFinset Finset.univ := by
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have he : e ⁻¹' {y} = {e.symm y} := by
    ext x
    exact e.eq_symm_apply.symm
  rw [he]
  simp [Fintype.card_congr e]

private theorem map_uniform_of_fiber_equiv {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (μ : Measure α) [IsProbabilityMeasure μ]
    (hμ : μ = Measure.uniformOfFinset Finset.univ) (f : α → β)
    (hf : ∀ x y : β, Nonempty ({a // f a = x} ≃ {a // f a = y})) :
    μ.map f = Measure.uniformOfFinset Finset.univ := by
  classical
  have hm : Measurable f := measurable_of_finite _
  apply eq_uniform_of_singleton_eq
  intro x y
  obtain ⟨e⟩ := hf x y
  have hc := Fintype.card_congr e
  simp only [Fintype.card_subtype] at hc
  simp only [Measure.map_apply hm (measurableSet_singleton _), hμ,
    Measure.uniformOfFinset_apply, Set.mem_preimage, Set.mem_singleton_iff, hc]

private theorem additive_fiber_equiv {α β A B : Type*} [AddGroup A] [AddCommGroup B]
    (a : α ≃ A) (b : B ≃ β) (F : A →+ B) (hF : Surjective F) (x y : β) :
    Nonempty ({r // b (F (a r)) = x} ≃ {r // b (F (a r)) = y}) := by
  obtain ⟨t, ht⟩ := hF (b.symm y - b.symm x)
  refine ⟨Equiv.subtypeEquiv ((a.trans (Equiv.addRight t)).trans a.symm) (fun r => ?_)⟩
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  change b (F (a r)) = x ↔ b (F (a r + t)) = y
  simp only [map_add, ht, ← b.eq_symm_apply]
  constructor <;> intro h
  · rw [h, add_sub_cancel]
  · exact add_right_cancel (h.trans (add_sub_cancel (b.symm x) (b.symm y)).symm)

private def rowLinear {K : ℕ} (e : Fin K → ZMod 2) :
    (Option (Fin K) → ZMod 2) →+ ZMod 2 where
  toFun r := r none + ∑ k, r (some k) * e k
  map_zero' := by simp
  map_add' r s := by
    simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    abel

private theorem rowLinear_apply {K : ℕ} (e : Fin K → ZMod 2) (r : Option (Fin K) → ZMod 2) :
    rowLinear e r = r none + ∑ k, r (some k) * e k := by
  rw [rowLinear]
  rfl

private theorem rowLinear_surjective {K : ℕ} (e : Fin K → ZMod 2) : Surjective (rowLinear e) := by
  intro b
  refine ⟨fun | none => b | some _ => 0, ?_⟩
  simp [rowLinear_apply]

private theorem rowLinear_prod_surjective {K : ℕ} {e f : Fin K → ZMod 2} (h : e ≠ f) :
    Surjective ((rowLinear e).prod (rowLinear f)) := by
  classical
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  intro y
  let t := (y.2 - y.1) / (f k - e k)
  let r : Option (Fin K) → ZMod 2 :=
    fun | none => y.1 - t * e k | some j => if j = k then t else 0
  have hsum (g : Fin K → ZMod 2) : ∑ j, r (some j) * g j = t * g k := by
    simp [r, ite_mul]
  have ht : t * (f k - e k) = y.2 - y.1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hk.symm)
  refine ⟨r, Prod.ext ?_ ?_⟩
  · change rowLinear e r = y.1
    rw [rowLinear_apply, hsum]
    simp [r]
  · change rowLinear f r = y.2
    rw [rowLinear_apply, hsum]
    change y.1 - t * e k + t * f k = y.2
    rw [mul_sub] at ht
    linear_combination ht

@[fun_prop] theorem measurable_rowBit {K : ℕ} (e : Fin K → ZMod 2) : Measurable (rowBit e) :=
  measurable_of_finite _

/-- The independent row bias makes the output bit fair at any fixed key. -/
theorem map_rowBit {K : ℕ} (e : Fin K → ZMod 2) : (rowSeedLaw K).map (rowBit e) = fairBit := by
  rw [fairBit]
  apply map_uniform_of_fiber_equiv _ (rowSeedLaw_eq_uniform K)
  exact additive_fiber_equiv (Equiv.piCongrRight fun _ => (ZMod.finEquiv 2).toEquiv)
    (ZMod.finEquiv 2).symm.toEquiv (rowLinear e) (rowLinear_surjective e)

/-- A column where the keys differ and the bias let the two output bits vary independently. -/
theorem map_rowBit_pair {K : ℕ} {e f : Fin K → ZMod 2} (h : e ≠ f) :
    (rowSeedLaw K).map (fun r => (rowBit e r, rowBit f r)) = fairBit.prod fairBit := by
  rw [pair_fair_eq_uniform]
  apply map_uniform_of_fiber_equiv _ (rowSeedLaw_eq_uniform K)
  exact additive_fiber_equiv (Equiv.piCongrRight fun _ => (ZMod.finEquiv 2).toEquiv)
    ((ZMod.finEquiv 2).symm.toEquiv.prodCongr (ZMod.finEquiv 2).symm.toEquiv)
    ((rowLinear e).prod (rowLinear f)) (rowLinear_prod_surjective h)

end GDD.Coins
