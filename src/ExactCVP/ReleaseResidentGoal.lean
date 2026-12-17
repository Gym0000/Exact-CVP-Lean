import ExactCVP.ReleaseExitFields

/-! # A resident implementation goal with the public bit costs discharged -/
namespace CVPRelease.ResidentGoal
open CVP.Parameters CVPRelease.Flow
open LinftySVP.Algorithm (Program)
open LinftySVP.Algorithm.Structured (At)
open Spec (Basis cvpBits)
open Ports

variable {body : Spec.Builder} {c : CVP.Parameters.Schedule} {ρ δ : ℝ} {S Z : Program}
    {T : ℕ → ℕ}

/-- This is the outstanding body obligation. Both cost laws must be uniform
in the original shape and input bit length. The result law is that of
the explicit driver. The writeback cost is paid separately. -/
def Required (body : Spec.Builder) (c : CVP.Parameters.Schedule) (S Z : Program)
    {ρ : ℝ} (hs : Spec.ExactSVP S ρ) (T : ℕ → ℕ) : Prop :=
  ∃ b f : Cost, HasRate b (1-alpha c) ∧ HasRate f 0 ∧
    ∀ m n, ∀ A : Basis m n, ∀ t : Fin m → ℚ, LinearIndependent ℚ A.col →
    ∀ v, Loaded c A t v → At (link body c S Z) v.pc (body c S Z) →
    let L := (cvpBits A t).length
    ∃ μ, ExitFields.BodyRun c (body c S Z) v L (b n L) (f n L)
      (Driver.law c S Z (Rect.cost hs) T A t) μ

theorem implements (fit : Fits c ρ δ) {hs : Spec.ExactSVP S ρ}
    (h : Required body c S Z hs T) : Implements body c S Z hs T := by
  obtain ⟨b,f,hb,hf,work⟩ := h
  let pc := 192+(body c S Z).length
  refine ⟨fun n L => b n L + ExitFields.overhead L (f n L) pc,
    hb.add ((ExitFields.rate hf pc).raise (sub_nonneg.mpr fit.alpha_lt_one.le)),?_⟩
  intro m n A t independent v loaded pl
  obtain ⟨_,done⟩ := work m n A t independent v loaded pl
  exact ExitFields.refine_run independent t done

theorem quantitative
    (work : ∀ {c : CVP.Parameters.Schedule} {S Z : Program} {ρ δ : ℝ},
      Fits c ρ δ → ∀ hs : Spec.ExactSVP S ρ, Spec.Triangle Z δ →
        ∀ T K, 0 < (K:ℕ) → (∀ P : ℕ, 2 ≤ P → ((T P:ℕ):ℝ) ≤ K * (P:ℝ)^((3:ℝ)-δ)) →
          Signed.Calls Z T → Required body c S Z hs T) :
    Public.QuantitativeReduction (link body) := by
  apply Ports.quantitative
  intro c S Z ρ δ fit hs hz T K positive rate calls
  exact implements fit (work fit hs hz T K positive rate calls)

end CVPRelease.ResidentGoal
