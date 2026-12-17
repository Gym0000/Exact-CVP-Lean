import ExactCVP.ReleaseSeriesCoin
import ExactCVP.ReleaseScalar
import ExactCVP.ReleaseScalarBounds

/-!
# One shifted scalar from an integer polynomial coin

Numerator and denominator go directly from the distance difference into
the Taylor loop. There is no requirement to cancel a common factor.
-/
namespace CVPRelease.IntegerSampler
open GDD.Sampling ScalarBounds

def ticket (q c : ℚ) (h : ℕ) (k : ℤ) : ℕ :=
  Series.coin h (exponentNum q c k) (exponentDen q c)

/-- A record update changes neither the loop cap nor the consumed slice. -/
def plan (q c δ : ℚ) : Scalar.Params :=
  { Scalar.parameters (.shifted c) q δ with numerator := ticket q c (Scalar.coinBits δ) }

def program (q c δ : ℚ) : Scalar.Tape (Scalar.tapeBits (.shifted c) q δ) → ℤ :=
  (plan q c δ).sample

theorem ticket_spec {q : ℚ} (hq : 0 < q) (c : ℚ) (h : ℕ) (k : ℤ) :
    ticket q c h k ≤ 2^h ∧
    |(ticket q c h k : ℝ) / ((2 ^ h : ℕ) : ℝ) -
      scalarRelativeWeight (.shifted c) q k| ≤ (1/2:ℝ)^h := by
  have cert := Series.coin_spec h (exponentNum_nonneg q c k) (exponentDen_pos hq c)
  rw [ticket, Nat.cast_pow, Nat.cast_ofNat, scalarRelativeWeight_eq,
    scalarRelativeExponent_eq, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
  exact cert

theorem plan_eq (q c δ : ℚ) :
    let d := ScalarDomain.shifted c
    let T := scalarBudgetT δ
    let h := scalarBudgetCoinBits δ
    let b := scalarCeilWidth q
    plan q c δ = ⟨scalarBudgetJ T, h, scalarWindowCount d b T,
      scalarWindowValue d b T, d.mode, ticket q c h⟩ := by
  simp only [plan, Scalar.parameters_eq, Scalar.coinBits_eq]

theorem law (q c δ : ℚ) :
    let h := scalarBudgetCoinBits δ
    (Draw.uniform (Scalar.Tape (Scalar.tapeBits (.shifted c) q δ))).map (program q c δ) =
      scalarSampler (.shifted c) q δ h (ticket q c h) := by
  change (Draw.uniform (Scalar.Tape (plan q c δ).bits)).map (plan q c δ).sample = _
  rw [plan_eq]
  exact Scalar.Params.scalar_law _ _ _ _ _

theorem release {q δ : ℚ} (hq : 0 < q) (hδ : 0 < δ) (c : ℚ) :
    let d := ScalarDomain.shifted c
    let T := scalarBudgetT δ
    let h := scalarBudgetCoinBits δ
    let f := program q c δ
    let μ := (Draw.uniform (Scalar.Tape (Scalar.tapeBits d q δ))).map f
    μ = scalarSampler d q δ h (ticket q c h) ∧
      (∀ x, f x ∈ scalarWindow d (scalarCeilWidth q) T) ∧
      GDD.Prob.tvDist μ (scalarPMF (Real.sqrt_pos.mpr (by exact_mod_cast hq : (0:ℝ) < q))
        (c:ℝ)) ≤ (δ:ℝ) := by
  intro d T h f μ
  refine ⟨law q c δ, ?_, ?_⟩
  · intro x
    have hx : f x ∈ μ.support :=
      (PMF.mem_support_map_iff ..).mpr ⟨x, by
        change Draw.uniform _ x ≠ 0
        rw [Draw.uniform_apply]
        simp, rfl⟩
    rw [show μ = _ from law q c δ, scalarSampler_eq_firstAccepted] at hx
    obtain ⟨us,hu,eq⟩ := (PMF.mem_support_map_iff ..).mp hx
    rw [← eq]
    refine (scalarSampler_path d q δ h (ticket q c h) us ?_).2
    rw [PMF.mem_support_iff, GDD.Prob.iidList_apply] at hu
    split at hu
    · exact le_of_eq (by assumption)
    · exact False.elim (hu rfl)
  · rw [show μ = _ from law q c δ]
    refine tvDist_scalarSampler_le d hq hδ h (ticket q c h) (fun k _ =>
      (ticket_spec hq c h k).1) ?_
    exact fun k _ => (ticket_spec hq c h k).2.trans (scalarBudgetCoinBits_error hδ)

theorem tape_le {q : ℚ} (hq : 0 < q) (c : ℚ) {w p : ℕ}
    (width : ratBits q ≤ w) (hp : 1 ≤ p) :
    Scalar.tapeBits (.shifted c) q (1/2^p) ≤ 774840978 * (p+3)^2 * (w+4*p+42) := by
  rw [Scalar.tapeBits_eq]
  exact (resource_bounds c hq width hp).tape

end CVPRelease.IntegerSampler
