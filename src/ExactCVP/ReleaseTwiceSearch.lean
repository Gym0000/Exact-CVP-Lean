import ExactCVP.ReleaseTwiceTables

/-!
# Interpreting the signed-block search on the original CVP input

The executable caller is parameterized by an interpreter for the finite
signed experiments. Its PMF model uses the closed triangle solver from
the release specification, including on unsuccessful executions.
-/

namespace CVPRelease.Twice

open Spec
open CVP.Checks.AVW.Minimum (Coord)
open scoped ENNReal

namespace Tables

variable {m n u v w T : ℕ} (R : Tables n u v w) (h : Coeff n) (B : Basis m n)
  (t t₁ t₂ : Fin m → ℚ) (hT : 0 < T)

/-- Run the split caller and decode its answer, including its fallback. -/
def runWith {M : Type → Type} [Monad M]
    (draw : ∀ P : ℕ, ℕ → Walk.Experiment P (Option (Coord T)) → M (Option (Coord T))) :
    M (Coeff n) :=
  R.decode h <$> (R.search h B t t₁ t₂ hT).runWith draw

/-- Distribution on original integer coefficients. -/
noncomputable def law (solver : LinftySVP.Algorithm.Program) (τ : ℕ → ℕ) : PMF (Coeff n) :=
  ((R.search h B t t₁ t₂ hT).law solver τ).map (R.decode h)

theorem runWith_law (solver : LinftySVP.Algorithm.Program) (τ : ℕ → ℕ) :
    R.runWith h B t t₁ t₂ hT (M := PMF) (fun P k e => e.eval (Signed.oracle solver τ P k)) =
      R.law h B t t₁ t₂ hT solver τ := by
  rw [runWith, Split.Search.runWith_law]
  rfl

variable {t t₁ t₂} {solver : LinftySVP.Algorithm.Program} {τ : ℕ → ℕ}

/-- Retain all split certificates, with the success event now expressed
solely by original CVP nearestness of the decoded coefficient. -/
theorem guarantee (calls : Signed.Calls solver τ) (place : Placement t t₁ t₂)
    (e : R.Compatible) (hit : R.Represents h B t) :
    (R.search h B t t₁ t₂ hT).Guarantee solver τ {p | Nearest B t (R.decode h p)} := by
  let C := prepare B t t₁ t₂
  have eq : {p | Nearest B t (R.decode h p)} = {p | (R.input C h).Optimal p} := by
    ext p
    exact (R.optimal_iff_nearest h B place e hit p).symm
  rw [eq]
  simp only [Split.IntInput.Optimal, Split.IntInput.cost_eq]
  exact Split.integer_guarantee calls (R.wRows C h) (R.zRows C) (R.vRows C h)
    R.hu R.hv R.hw hT

theorem success (calls : Signed.Calls solver τ) (place : Placement t t₁ t₂)
    (e : R.Compatible) (hit : R.Represents h B t) :
    (2 : ℝ≥0∞) / 3 ≤ (R.law h B t t₁ t₂ hT solver τ).toOuterMeasure {z | Nearest B t z} := by
  rw [law, PMF.toOuterMeasure_map_apply]
  exact (R.guarantee h B hT calls place e hit).success

/-- The same success probability applies jointly to the coefficient and
certified execution records for every scheduled block. -/
theorem certified_success (calls : Signed.Calls solver τ) (place : Placement t t₁ t₂)
    (e : R.Compatible) (hit : R.Represents h B t) :
    let S := R.search h B t t₁ t₂ hT
    (2 : ℝ≥0∞) / 3 ≤ (S.records solver τ).toOuterMeasure
      {xs | S.Certified solver τ xs ∧ Nearest B t (R.decode h (S.output xs))} :=
  (R.guarantee h B hT calls place e hit).joint

end Tables

/-- A single solver time function works simultaneously for all rectangles,
all block sizes, both target placements, and all original CVP inputs. -/
theorem triangle_twice {solver : LinftySVP.Algorithm.Program} {δ : ℝ} (hz : Triangle solver δ) :
    ∃ (τ : ℕ → ℕ) (K : ℕ), 0 < K ∧
      (∀ P : ℕ, 2 ≤ P → (τ P : ℝ) ≤ K * (P : ℝ)^((3 : ℝ) - δ)) ∧
      Signed.Calls solver τ ∧
      ∀ {m n u v w T : ℕ} (R : Tables n u v w) (h : Coeff n) (B : Basis m n)
        (t t₁ t₂ : Fin m → ℚ) (hT : 0 < T),
        Placement t t₁ t₂ → R.Compatible → R.Represents h B t →
        (2 : ℝ≥0∞) / 3 ≤ (R.law h B t t₁ t₂ hT solver τ).toOuterMeasure
          {z | Nearest B t z} := by
  obtain ⟨τ, K, pos, bound, calls⟩ := Signed.calls_of_triangle solver hz
  exact ⟨τ, K, pos, bound, calls, fun R h B _ _ _ hT => R.success h B hT calls⟩

#print axioms Tables.runWith
#print axioms Tables.law
#print axioms Tables.runWith_law
#print axioms Tables.guarantee
#print axioms Tables.success
#print axioms Tables.certified_success
#print axioms triangle_twice

end CVPRelease.Twice
