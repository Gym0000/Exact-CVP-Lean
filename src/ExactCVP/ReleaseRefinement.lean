import ExactCVP.ReleasePorts

/-!
# Remaining proof for a proposed implementation body

This separates the unresolved physical refinement from the already
proved probability calculation. Nothing about nearest points occurs
among the requirements on the resident driver.
-/
namespace CVPRelease.Ports
open CVP.Parameters
open LinftySVP.Algorithm (Program)
open LinftySVP.Algorithm.Structured (At)
open Spec (Basis cvpBits)
open CVPRelease.Flow

variable {c : CVP.Parameters.Schedule} {ρ δ : ℝ} {body : Spec.Builder} {S Z : Program}

/-- Budget, placement and same-exit agreement with the explicit driver.
There is no claim here that an arbitrary piece of code meets this contract. -/
def Implements (body : Spec.Builder) (c : CVP.Parameters.Schedule) (S Z : Program)
    {ρ : ℝ} (hs : Spec.ExactSVP S ρ) (T : ℕ → ℕ) : Prop :=
  ∃ b : Cost, HasRate b (1-alpha c) ∧
    ∀ m n, ∀ A : Basis m n, ∀ t : Fin m → ℚ, LinearIndependent ℚ A.col →
    ∀ v, Loaded c A t v → At (link body c S Z) v.pc (body c S Z) →
    ∃ μ, Refines c (body c S Z) v (b n (cvpBits A t).length)
      (Driver.law c S Z (Rect.cost hs) T A t) μ

theorem exact (fit : Fits c ρ δ) (hs : Spec.ExactSVP S ρ) {T : ℕ → ℕ}
    (calls : Signed.Calls Z T) (impl : Implements body c S Z hs T) :
    Spec.ExactCVP (link body c S Z) (1-alpha c) := by
  obtain ⟨b,rate,work⟩ := impl
  let cost : Cost := fun n L => front c L + b n L
  have hα := sub_nonneg.mpr fit.alpha_lt_one.le
  have all : HasRate cost (1-alpha c) := ((SafeStart.budget_rate c 192).raise hα).add rate
  refine ⟨withSpace cost, all.space hα, ?_⟩
  intro m n A t full
  obtain ⟨k,v,entry,spent,time,loaded⟩ := load c (body c S Z) A t (fun _ => fit.qmin)
  have pl : At (link body c S Z) v.pc (body c S Z) := by
    rw [loaded.pc]
    exact (suffix c _).1
  obtain ⟨_,proof⟩ := work m n A t full v loaded pl
  obtain ⟨_,paid⟩ := finish entry spent time proof (Driver.success A t fit hs calls full)
  exact paid.charged

theorem quantitative
    (work : ∀ {c : CVP.Parameters.Schedule} {S Z : Program} {ρ δ : ℝ},
      Fits c ρ δ → ∀ hs : Spec.ExactSVP S ρ, Spec.Triangle Z δ →
        ∀ T K, 0 < (K:ℕ) → (∀ P : ℕ, 2 ≤ P → ((T P:ℕ):ℝ) ≤ K * (P:ℝ)^((3:ℝ)-δ)) →
          Signed.Calls Z T → Implements body c S Z hs T) :
    Public.QuantitativeReduction (link body) := by
  intro c S Z ρ δ fit hs hz
  obtain ⟨T,K,positive,rate,calls⟩ := Signed.calls_of_triangle Z hz
  exact exact fit hs calls (work fit hs hz T K positive rate calls)

#print axioms image
#print axioms link
#print axioms finish
#print axioms exact
#print axioms quantitative
end CVPRelease.Ports
