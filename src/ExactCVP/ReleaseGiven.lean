import ExactCVP.ReleaseListProgram
import ExactCVP.ReleaseActualTags

/-!
# The list law conditional on a single preprocessed movement list

The same fixed movement prefix may serve all labels and both targets.
Only the fresh finite forest draws remain after this conditioning.
-/
noncomputable section
namespace CVPRelease.Given
open CVP CVP.FixedMoves CVP.Parameters CVP.IntegerAveraging CVP.ListCard CVP.ParityMass
open ForestInput GDD.Prob

/-- A conditional success bound on the good part of an arbitrary discrete law
(multiplicative good-environment lower bound). -/
theorem bind_lower {X Y : Type*} (μ : PMF X) (K : X → PMF Y) (D : Set X)
    (E : Set Y) {p q : ℝ} (hp : p ≤ eventProb μ D) (hq : 0 ≤ q)
    (h : ∀ x ∈ μ.support, x ∈ D → q ≤ eventProb (K x) E) :
    p*q ≤ eventProb (μ.bind K) E := by
  refine (mul_le_mul_of_nonneg_right hp hq).trans ?_
  rw [eventProb_bind,eventProb_eq_tsum,← tsum_mul_right]
  refine Summable.tsum_le_tsum ?_ (((summable_mass μ).indicator D).mul_right q)
    (summable_weighted _ (fun x => eventProb_nonneg (K x) E) (fun x => eventProb_le_one _ _))
  intro x
  by_cases hx : x ∈ D
  · rw [Set.indicator_of_mem hx]
    by_cases hs : x ∈ μ.support
    · exact mul_le_mul_of_nonneg_left (h x hs hx) ENNReal.toReal_nonneg
    · rw [(μ.apply_eq_zero_iff x).mpr hs]
      simp
  · rw [Set.indicator_of_notMem hx,zero_mul]
    exact mul_nonneg ENNReal.toReal_nonneg (eventProb_nonneg _ _)

variable {p n d a b : ℕ} {c : CVP.Parameters.Schedule} {ρ δ : ℝ}
    (A : Spec.Basis p n) (t : Fin p → ℚ) (q margin : ℚ) (us : List (Vec n))

def net (d b : ℕ) := NetDepth.Covered A d q (prefixOf A d b us)

theorem correct (fit : Fits c ρ δ) (ok : Regime.Valid c n) (ready : Projector.Ready A n)
    (sched : d = hot c n ∨ d = labels c n ∨ d = cold c n)
    (hq : 0 < q) (hδ : 0 ≤ margin) (tol : Real.pi / Real.log 2 * (margin:ℝ) ≤ d*(q:ℝ))
    (width : Grid.Admissible (groupOf A) d (Real.sqrt (q:ℝ)))
    (mass : ratio (groupOf A) (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^a)
    (covered : net A q us d b) :
    1-1/(2:ℝ)^(b+1) ≤ eventProb (ListProgram.given A t q margin RecPlan.fair d a b us)
      {ys | Lists.Good A t margin d a ys ∧ ys.Nodup} := by
  have reps : 32*(min n (a+18*d)+(b+2)) ≤ count n b :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (min_le_left ..) _)
  have fail := GeneralForest.hit fit p n d A t q margin a (b+2) _ (b+2)
    ok ready sched hq hδ tol width mass reps
  rw [eventProb_compl] at fail
  have small := GDD.Sampling.exp_neg_nat_le_half_pow (b+2)
  rw [one_div_pow] at small
  have loss : 1/(2:ℝ)^(b+2) + Real.exp (-((b+2:ℕ):ℝ)) ≤ 1/2^(b+1) := by
    refine (add_le_add_right small _).trans ?_
    rw [pow_succ _ (b+1)]
    field_simp
    norm_num
  rw [ListProgram.given,PMF.monad_map_eq_map,eventProb_map]
  refine (sub_le_comm.mp (fail.trans loss)).trans (eventProb_mono _ ?_)
  intro xs useful
  refine ⟨?_,List.Nodup.of_map _ (ListProgram.cap A t q margin d a b (us,xs)).2⟩
  change Lists.Good _ _ _ _ _ (ListProgram.finish A t q margin d a b (us,xs))
  rw [ListProgram.finish_eq]
  exact useful _ covered

theorem ratio_le (n : ℕ) : threshold n ≤ (2:ℝ)^table n := by
  rw [← Real.rpow_natCast]
  exact expTwo_le (table_round n).1

theorem conditional_cold (fit : Fits c ρ δ) (ok : Regime.Valid c n)
    (ready : Projector.Ready A n) (hq : 0 < q)
    (width : Grid.Admissible (groupOf A) (cold c n) (Real.sqrt (q:ℝ)))
    (mass : ratio (groupOf A) (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^(n-labels c n))
    (covered : net A q us (cold c n) b) :
    1-1/(2:ℝ)^(b+1) ≤ eventProb ((ListProgram.given A t q 0 RecPlan.fair (cold c n)
      (n-labels c n) b us).map (CleanList.choose A t)) {z | Spec.Nearest A t z} := by
  have tol : Real.pi / Real.log 2 * ((0:ℚ):ℝ) ≤ cold c n*(q:ℝ) := by
    rw [Rat.cast_zero,mul_zero]; positivity
  have h := correct A t q 0 us fit ok ready (Or.inr (Or.inr rfl)) hq le_rfl tol width mass covered
  rw [eventProb_map]
  exact h.trans (eventProb_mono _ (fun _ h => (CleanList.choose_good A t h.1).2))

end CVPRelease.Given
