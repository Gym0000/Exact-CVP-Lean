import ExactCVP.ReleaseServices
import ExactCVP.ReleaseGreedy

/-!
# One finite algorithm on every full-column-rank rational input

Schedule, basis and target are algorithm data. Each request asks for
a finite number of bits, one SVP reply or one ZWT decision. The clocks
enter only when assigning laws to those two requests.
-/
namespace CVPRelease.Driver

open Spec (Basis Coeff Nearest)
open CVPBase CVP.Parameters GDD.Prob
open Services
open scoped ENNReal

variable {m n : ℕ} {M : Type → Type} [Monad M]

def rounds (n : ℕ) := n + 3

def program (bits : RecPlan.SupplyBits M) (get : SVP m M) (guest : ZWT M)
    (c : CVP.Parameters.Schedule) (A : Basis m n) (t : Fin m → ℚ) : M (Coeff n) :=
  Greedy.program A (rounds n) get >>= after bits get guest c t

noncomputable section

def law (c : CVP.Parameters.Schedule) (S Z : FasterSVP.RAM.Program) (U : Cost) (T : ℕ → ℕ)
    (A : Basis m n) (t : Fin m → ℚ) :=
  program RecPlan.fair (oneSVP S U) (oneZWT Z T) c A t

variable {c : CVP.Parameters.Schedule} {ρ δ : ℝ} {S Z : FasterSVP.RAM.Program}
    {U : Cost} {T : ℕ → ℕ} (A : Basis m n) (t : Fin m → ℚ)

def Good : Set (LLLState m n) :=
  {s | Greedy.Output A s ∧ Greedy.Optimal s.basis ∧ Projector.Ready s.basis n}

theorem prepared (hs : Spec.ExactSVP S ρ) (hA : LinearIndependent ℚ A.col) :
    26/27 ≤ eventProb (Greedy.law A (rounds n) S (Rect.cost hs)) (Good A) := by
  let μ := Greedy.law A (rounds n) S (Rect.cost hs)
  let miss := (n:ℝ≥0∞) * ((1:ℝ≥0∞)/3)^(rounds n)
  have h : 1 ≤ μ.toOuterMeasure (Good A) + miss :=
    tsub_le_iff_right.mp (Greedy.law_success A (rounds n) hs hA)
  have hm : miss ≠ ⊤ := by unfold miss; finiteness
  have hp := outerMeasure_ne_top μ (Good A)
  have goal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hp,hm⟩) h
  rw [ENNReal.toReal_one,ENNReal.toReal_add hp hm] at goal
  have loss : miss.toReal ≤ 1/27 := by
    simp only [miss,rounds,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow,
      ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat]
    exact failure_bound n
  change (26:ℝ)/27 ≤ (μ.toOuterMeasure (Good A)).toReal
  linarith only [goal,loss]

theorem law_bind :
    law c S Z U T A t =
      (Greedy.law A (rounds n) S U).bind (after RecPlan.fair (oneSVP S U) (oneZWT Z T) c t) := rfl

/-- No small-rank cutoff, success certificate or good index is a hypothesis. -/
theorem success (fit : Fits c ρ δ) (hs : Spec.ExactSVP S ρ) (hz : Signed.Calls Z T)
    (hA : LinearIndependent ℚ A.col) :
    455/512 ≤ eventProb (law c S Z (Rect.cost hs) T A t) {z | Nearest A t z} := by
  rw [law_bind]
  refine le_trans (by norm_num : (455:ℝ)/512 ≤ (26/27)*(945/1024)) ?_
  refine Given.bind_lower _ _ _ _ (prepared A hs hA) (by norm_num) ?_
  rintro s _ ⟨out,opt,ready⟩
  exact Services.success hs fit hz t s out.represents out.unimodular out.sizeReduced opt ready

/-- The quantitative witness clocks are uniform over all valid inputs.
The probability conclusion is for the driver, with no host cost claim. -/
theorem reduction (fit : Fits c ρ δ) (hs : Spec.ExactSVP S ρ) (hz : Spec.Triangle Z δ) :
    ∃ U : Cost, ∃ T K, HasRate U ρ ∧ 0 < (K:ℕ) ∧
      (∀ P : ℕ, 2 ≤ P → ((T P:ℕ):ℝ) ≤ K * (P:ℝ)^((3:ℝ)-δ)) ∧
      Signed.Calls Z T ∧ ∀ m n, ∀ B : Basis m n, ∀ y : Fin m → ℚ,
      LinearIndependent ℚ B.col →
      455/512 ≤ eventProb (law c S Z U T B y) {z | Nearest B y z} := by
  obtain ⟨τ,K,hK,rate,calls⟩ := Signed.calls_of_triangle Z hz
  exact ⟨Rect.cost hs,τ,K,Rect.cost_rate hs,hK,rate,calls,
    fun _ _ B y hB => success B y fit hs calls hB⟩

end
#print axioms program
#print axioms prepared
#print axioms success
#print axioms reduction
end CVPRelease.Driver
