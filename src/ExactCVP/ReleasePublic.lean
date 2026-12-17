import ExactCVP.ReleaseAssembly

/-!
# Public quantitative guarantee for a fixed program constructor

The program argument remains exposed. All admissible integer schedules
work. In particular no witness of a time or space bound is an input to
the constructor. Existence of a schedule and of a program are corollaries.
The remaining construction obligation is stated separately in 'fromTerminals'.
-/
namespace CVPRelease.Public

open CVP.Parameters
open LinftySVP.Algorithm (Program)

def QuantitativeReduction (compile : Spec.Builder) : Prop :=
  ∀ {c : CVP.Parameters.Schedule} {S Z : Program} {ρ δ : ℝ},
    Fits c ρ δ → Spec.ExactSVP S ρ → Spec.Triangle Z δ →
      Spec.ExactCVP (compile c S Z) (1 - alpha c)

variable {make : Spec.Builder}

theorem fromTerminals
    (work : ∀ (ρ δ : ℝ) (c : CVP.Parameters.Schedule), Fits c ρ δ →
      ∀ S Z, Spec.ExactSVP S ρ → Spec.Triangle Z δ → Assembly.Funded (make c S Z) c) :
    QuantitativeReduction make := by
  intro c S Z ρ δ hc hs hz
  exact Assembly.close hc (work ρ δ c hc S Z hs hz)

theorem QuantitativeReduction.scaled (h : QuantitativeReduction make)
    {ρ δ : ℝ} (hr : ρ < 1) (hd : 0 < δ) :
    let c := CVPRelease.Schedule.scaled (CVPRelease.Schedule.chooseK ρ δ)
    Fits c ρ δ ∧ min 1 (min (1-ρ) δ) / 2000000000000000 ≤ alpha c ∧
      1-alpha c < 1 ∧ ∀ S Z, Spec.ExactSVP S ρ → Spec.Triangle Z δ →
        Spec.ExactCVP (make c S Z) (1-alpha c) := by
  have fit := CVPRelease.Schedule.scaled_fits hr hd
  exact ⟨fit, (CVPRelease.Schedule.linear_gap hr hd).2,
    sub_lt_self _ fit.margins.saving, fun _ _ s z => h fit s z⟩

theorem QuantitativeReduction.reduction (h : QuantitativeReduction make) :
    Spec.Reduction make := by
  intro ρ δ hr hd
  obtain ⟨fit,_,lt,solve⟩ := h.scaled hr hd
  exact ⟨_,_,fit,lt,solve⟩

theorem QuantitativeReduction.existence (h : QuantitativeReduction make) :
    Spec.Theorem12 := ⟨make, h.reduction⟩

theorem QuantitativeReduction.paper (h : QuantitativeReduction make)
    {S Z : Program} (hs : Spec.ExactSVP S (7314/10000)) (hz : Spec.Triangle Z (17/10000)) :
    Spec.ExactCVP (make paper S Z) (1-alpha paper) :=
  h CVPRelease.Schedule.gfh_fits hs hz

end CVPRelease.Public
