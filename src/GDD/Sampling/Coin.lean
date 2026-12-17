module

public import GDD.Prob.TV

/-! # Bernoulli coins and failure mass for discrete experiments -/

public section

noncomputable section

open scoped ENNReal

namespace GDD.Sampling

/-- A Bernoulli coin, with `true` as its success outcome. -/
def coin (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (if b then a else 1 - a)) (by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [← ENNReal.ofReal_add ha₀ (sub_nonneg.mpr ha₁), add_sub_cancel, ENNReal.ofReal_one])

theorem coin_apply {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (b : Bool) :
    coin a ha₀ ha₁ b = ENNReal.ofReal (if b then a else 1 - a) := by
  unfold coin
  exact PMF.ofFintype_apply _ b

theorem tvDist_coin {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    Prob.tvDist (coin a ha₀ ha₁) (coin b hb₀ hb₁) = |a - b| := by
  rw [Prob.tvDist_def, tsum_fintype, Fintype.sum_bool]
  simp only [coin_apply, Bool.false_eq_true, ite_false, ite_true, ENNReal.toReal_ofReal ha₀,
    ENNReal.toReal_ofReal hb₀, ENNReal.toReal_ofReal (sub_nonneg.mpr ha₁),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hb₁)]
  rw [show 1 - a - (1 - b) = -(a - b) by ring, abs_neg]
  ring

/-- The failure atom carries the whole mass outside the successful returns. -/
theorem none_mass_eq {α : Type*} (μ : PMF (Option α)) :
    (μ none).toReal = 1 - ∑' x : α, (μ (some x)).toReal := by
  classical
  have h := (Prob.summable_mass μ).tsum_eq_add_tsum_ite none
  rw [Prob.tsum_mass] at h
  have htail :
      (∑' o : Option α, if o = none then 0 else (μ o).toReal) = ∑' x : α, (μ (some x)).toReal := by
    have he := (Option.some_injective α).tsum_eq
      (f := fun o : Option α ↦ if o = none then 0 else (μ o).toReal)
      (by
        intro o ho
        cases o with
        | none => simp [Function.mem_support] at ho
        | some x => exact ⟨x, rfl⟩)
    simpa using he.symm
  rw [htail] at h
  linarith

end GDD.Sampling
