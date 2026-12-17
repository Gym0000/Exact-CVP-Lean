import ExactCVP.ReleaseReverseRates

/-!
# Theorem 1.2. A quantitative exact CVP reduction on the randomized log-cost RAM

The executable builder takes only the integer schedule and the two
standalone guest programs. The proofs below never become instructions or
advice. The first conclusion covers every fitting integer schedule.
The scaled schedule and existential formulation follow separately.
-/
namespace CVPRelease
open LinftySVP.Algorithm (Program EveryExecution execute)
open CVP.Parameters (Cost Fits HasRate alpha)
open Spec (Basis Coeff cvpBits)
open scoped ENNReal

namespace ReleaseImage

theorem estimates_closed : Estimates :=
  estimates (local_of_lists (apply_rates (ListPrices.list_rates
    (ListPrices.root_rates ListPrices.reverse_rates ListPrices.forward_rates))))

theorem quantitative_reduction : Public.QuantitativeReduction compile :=
  ListPrices.from_reversal ListPrices.reverse_rates

theorem applied {c : CVP.Parameters.Schedule} {S Z : Program} {ρ δ : ℝ}
    (fit : Fits c ρ δ) (svp : Spec.ExactSVP S ρ) (triangle : Spec.Triangle Z δ) :
    ∃ T : Cost, HasRate T (1-alpha c) ∧
      ∀ (m n : ℕ) (B : Basis m n) (t : Fin m → ℚ), LinearIndependent ℚ B.col →
      let p := compile c S Z
      let u := cvpBits B t
      let b := T n u.length
      EveryExecution p u (b+1) b b (Spec.CVPOutput n) ∧
        (2 : ℝ≥0∞) / 3 ≤ (execute p u (b+1)).toOuterMeasure
          {s | ∃ z : Coeff n, Spec.Stores s.mem (Spec.answer z) ∧ Spec.Nearest B t z} :=
  quantitative_reduction fit svp triangle

theorem scaled {ρ δ : ℝ} (hr : ρ < 1) (hd : 0 < δ) :
    let c := Schedule.scaled (Schedule.chooseK ρ δ)
    Fits c ρ δ ∧ min 1 (min (1-ρ) δ) / 2000000000000000 ≤ alpha c ∧
      1-alpha c < 1 ∧ ∀ S Z : Program, Spec.ExactSVP S ρ → Spec.Triangle Z δ →
        Spec.ExactCVP (compile c S Z) (1-alpha c) :=
  Public.QuantitativeReduction.scaled quantitative_reduction hr hd

theorem reduction_closed : Spec.Reduction compile :=
  Public.QuantitativeReduction.reduction quantitative_reduction

end ReleaseImage

theorem theorem12 : Spec.Theorem12 :=
  ⟨ReleaseImage.compile,ReleaseImage.reduction_closed⟩

#print axioms ReleaseImage.compile
#print axioms ReleaseImage.estimates_closed
#print axioms ReleaseImage.quantitative_reduction
#print axioms ReleaseImage.applied
#print axioms ReleaseImage.scaled
#print axioms ReleaseImage.reduction_closed
#print axioms theorem12
end CVPRelease
