module

public import GDD.Prob.TV

/-! Data processing and comparison of mixtures of probability kernels. -/

public section

noncomputable section

namespace GDD.Prob

variable {α β : Type*}

/-- Applying a common probability kernel contracts total variation. -/
theorem tvDist_bind_le (μ ν : PMF α) (K : α → PMF β) :
    tvDist (μ.bind K) (ν.bind K) ≤ tvDist μ ν := by
  refine (tvDist_le_iff_eventProb_sub_le _ _ _).2 fun E => ?_
  rw [eventProb_bind, eventProb_bind]
  exact tsum_weighted_sub_le_tvDist μ ν (fun x => eventProb_nonneg (K x) E)
    (fun x => eventProb_le_one (K x) E)

/-- Mixing two kernels with the same weights costs at most the average of their TV distances. -/
theorem tvDist_bind_le_tsum (μ : PMF α) (K L : α → PMF β) :
    tvDist (μ.bind K) (μ.bind L) ≤ ∑' x, (μ x).toReal * tvDist (K x) (L x) := by
  refine (tvDist_le_iff_eventProb_sub_le _ _ _).2 fun E => ?_
  have hs (P : α → PMF β) : Summable fun x => (μ x).toReal * eventProb (P x) E :=
    summable_weighted μ (fun x => eventProb_nonneg (P x) E) (fun x => eventProb_le_one (P x) E)
  rw [eventProb_bind, eventProb_bind, ← (hs K).tsum_sub (hs L)]
  refine ((hs K).sub (hs L)).tsum_le_tsum (fun x => ?_)
    (summable_weighted μ (fun x => tvDist_nonneg (K x) (L x)) (fun x => tvDist_le_one (K x) (L x)))
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (eventProb_sub_le_tvDist (K x) (L x) E) ENNReal.toReal_nonneg

theorem tvDist_bind_le_of_support (μ : PMF α) (K L : α → PMF β) {ε : ℝ}
    (h : ∀ x ∈ μ.support, tvDist (K x) (L x) ≤ ε) :
    tvDist (μ.bind K) (μ.bind L) ≤ ε :=
  (tvDist_bind_le_tsum μ K L).trans (tsum_weighted_le_of_support μ
    (summable_weighted μ (fun x => tvDist_nonneg (K x) (L x)) (fun x => tvDist_le_one (K x) (L x))) h)

theorem tvDist_bind_le_iSup (μ : PMF α) (K L : α → PMF β) :
    tvDist (μ.bind K) (μ.bind L) ≤ ⨆ x : μ.support, tvDist (K x) (L x) := by
  have hb : BddAbove (Set.range fun x : μ.support => tvDist (K x) (L x)) :=
    ⟨1, Set.forall_mem_range.mpr fun x => tvDist_le_one (K x) (L x)⟩
  exact tvDist_bind_le_of_support μ K L (fun x hx => le_ciSup hb ⟨x, hx⟩)

/-- A change of the input law and a change of the kernel have additive TV budgets. -/
theorem tvDist_bind_le_add (μ ν : PMF α) (K L : α → PMF β) {ε : ℝ}
    (h : ∀ x ∈ ν.support, tvDist (K x) (L x) ≤ ε) :
    tvDist (μ.bind K) (ν.bind L) ≤ tvDist μ ν + ε :=
  (tvDist_triangle _ (ν.bind K) _).trans
    (add_le_add (tvDist_bind_le μ ν K) (tvDist_bind_le_of_support ν K L h))

/-- Replacing a kernel on a bad environment costs at most the probability of that environment.
On good supported environments the two kernels may still incur the uniform error `ε`. -/
theorem tvDist_bind_le_of_good (μ : PMF α) (K L : α → PMF β) (G : Set α) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ x ∈ μ.support, x ∈ G → tvDist (K x) (L x) ≤ ε) :
    tvDist (μ.bind K) (μ.bind L) ≤ eventProb μ Gᶜ + ε := by
  classical
  have hs : Summable fun x => (μ x).toReal * Gᶜ.indicator (fun _ => (1 : ℝ)) x :=
    summable_weighted μ (Set.indicator_nonneg fun _ _ => zero_le_one)
      (fun _ => Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one))
  have hεs := (summable_mass μ).mul_right ε
  calc
    _ ≤ ∑' x, (μ x).toReal * tvDist (K x) (L x) := tvDist_bind_le_tsum μ K L
    _ ≤ ∑' x, ((μ x).toReal * Gᶜ.indicator (fun _ => (1 : ℝ)) x + (μ x).toReal * ε) := by
      refine (summable_weighted μ (fun x => tvDist_nonneg (K x) (L x))
        (fun x => tvDist_le_one (K x) (L x))).tsum_le_tsum (fun x => ?_) (hs.add hεs)
      rw [← mul_add]
      by_cases hx : x ∈ μ.support
      · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        by_cases hg : x ∈ G
        · simpa [hg] using h x hx hg
        · simpa [hg] using (tvDist_le_one (K x) (L x)).trans (le_add_of_nonneg_right hε)
      · simp [(μ.apply_eq_zero_iff x).2 hx]
    _ = eventProb μ Gᶜ + ε := by
      rw [hs.tsum_add hεs, ← eventProb_eq_tsum_weighted, tsum_mul_right, tsum_mass, one_mul]

end GDD.Prob
