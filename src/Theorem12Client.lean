import ReleaseTheorem12

/-! External client. Expand both contracts and the conclusion down to
the same randomized physical executions and original-basis coefficients. -/
namespace CheckCVP12
open CVPRelease
open LinftySVP.Algorithm (Program Memory execute readBits WellFormedBuffer)
open CVP.Parameters (Cost HasRate Fits alpha)
open CVPBase.Distance (squared)
open Spec (Basis Coeff)
open scoped ENNReal

def build : Spec.Builder := ReleaseImage.compile

def writes (u : Memory) (w : List Bool) : Prop := WellFormedBuffer u ∧ readBits u = w

noncomputable def trial (p : Program) (i : List Bool) (b : ℕ)
    (format success : Memory → Prop) : Prop :=
  let law := execute p i (b+1)
  (∀ s ∈ law.support, s.halted = true ∧ s.time ≤ b ∧ s.peak ≤ b ∧ format s.mem) ∧
  (2 : ℝ≥0∞) / 3 ≤ law.toOuterMeasure {s | success s.mem}

def answer {n : ℕ} (z : Coeff n) :=
  true :: CVPBase.Encoding.encode (List.ofFn z)

noncomputable def svp (S : Program) (ρ : ℝ) : Prop :=
  ∃ T : Cost, HasRate T ρ ∧ ∀ m n (B : Basis m n), 0 < n → LinearIndependent ℚ B.col →
    trial S (Spec.svpBits B) (T n (Spec.svpBits B).length) (fun _ => True)
      (fun u => ∃ z : Coeff n, writes u (answer z) ∧ z ≠ 0 ∧
        ∀ y : Coeff n, y ≠ 0 → squared B 0 z ≤ squared B 0 y)

noncomputable def triangle (Z : Program) (δ : ℝ) : Prop :=
  ∃ T : ℕ → ℕ, ∃ K : ℕ, 0 < K ∧
    (∀ N : ℕ, 2 ≤ N → (T N:ℝ) ≤ K * (N:ℝ)^((3:ℝ)-δ)) ∧
    ∀ N (A B C : Fin N → Fin N → ℤ), 2 ≤ N →
      (∀ i j, (A i j).natAbs ≤ N^11) → (∀ i j, (B i j).natAbs ≤ N^11) →
      (∀ i j, (C i j).natAbs ≤ N^11) →
      trial Z (Spec.zwtBits A B C) (T N) (fun _ => True) (fun u =>
        ∃ b : Bool, writes u [b] ∧ (b = true ↔ ∃ i j k, A i j+B j k+C i k = 0))

noncomputable def solves (p : Program) (τ : ℝ) : Prop :=
  ∃ T : Cost, HasRate T τ ∧ ∀ m n (B : Basis m n) (t : Fin m → ℚ),
    LinearIndependent ℚ B.col →
    let u := Spec.cvpBits B t
    trial p u (T n u.length)
      (fun v => writes v [false] ∨ ∃ z : Coeff n, writes v (answer z))
      (fun v => ∃ z : Coeff n, writes v (answer z) ∧
        ∀ y : Coeff n, squared B t z ≤ squared B t y)

theorem applied {c : CVP.Parameters.Schedule} {S Z : Program} {ρ δ : ℝ} (fit : Fits c ρ δ)
    (hs : svp S ρ) (hz : triangle Z δ) : solves (build c S Z) (1-alpha c) :=
  ReleaseImage.quantitative_reduction fit hs hz

theorem quantitative (ρ δ : ℝ) (hr : ρ < 1) (hd : 0 < δ) :
    ∃ c : CVP.Parameters.Schedule, Fits c ρ δ ∧
      min 1 (min (1-ρ) δ) / 2000000000000000 ≤ alpha c ∧ 1-alpha c < 1 ∧
      ∀ S Z, svp S ρ → triangle Z δ → solves (build c S Z) (1-alpha c) := by
  obtain ⟨fit,margin,le,_⟩ := ReleaseImage.scaled hr hd
  exact ⟨_,fit,margin,le,fun _ _ hs hz => applied fit hs hz⟩

example (c : CVP.Parameters.Schedule) (S Z : Program) :
    (build c S Z).length = 44793 + 32*S.length + 32*Z.length := ReleaseImage.length c S Z

example : Spec.Theorem12 := CVPRelease.theorem12
example : Spec.Reduction build := ReleaseImage.reduction_closed
example : Public.QuantitativeReduction build := ReleaseImage.quantitative_reduction

#print axioms CheckCVP12.build
#print axioms CVPRelease.ReleaseImage.compile
#print axioms CVPRelease.ReleaseImage.quantitative_reduction
#print axioms CVPRelease.ReleaseImage.applied
#print axioms CVPRelease.ReleaseImage.scaled
#print axioms CVPRelease.ReleaseImage.estimates_closed
#print axioms CVPRelease.ReleaseImage.reduction_closed
#print axioms CVPRelease.theorem12
#print axioms CheckCVP12.applied
#print axioms CheckCVP12.quantitative
end CheckCVP12
