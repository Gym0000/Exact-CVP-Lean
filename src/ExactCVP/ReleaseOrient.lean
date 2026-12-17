import ExactCVP.ReleaseDenseCoeff
import ExactCVP.ReleaseActualTags
import ExactCVP.ReleaseCleanList
import ExactCVP.ReleaseOrientLaw
import ExactCVP.ReleaseOrientGeometry

/-!
# Uniform search on two correct CVP lists

* `program` compares the length product with the integer cutoff. It scans
  all shifted pair sums on the sparse side and runs both dense orders
  otherwise. The original rational score resolves all comparisons.
* `law` uses uniform bit tapes and the same signed interpreter throughout.
  `law_sparse` and `law_dense` identify its complete branch distributions.
* `success` conditions only on the supplied usable tape and correct lists
  in addition to the schedule, lattice, cold width and solver hypotheses.
  The minimizer and the choice of a favorable order are proof data.

The result concerns the returned coefficient. It makes no machine cost claim.
-/

namespace CVPRelease.Orient

open Spec ActualTags CVP CVP.Parameters CVP.ListCard CVP.FixedMoves CVP.ParityMass
open GDD.Prob

variable {p n : ℕ} {c : Schedule} {B : Basis p n} {t : Fin p → ℚ}
    {m : groupOf B} {w : Fin n → Bool} {xs ys : List (Coeff n)}
    {Z : LinftySVP.Algorithm.Program} {T : ℕ → ℕ} {tHot : ℝ}

/-- In the sparse branch any budgets for which the two lists are correct
suffice. The nearest pair furnished by usability occurs in the scan. -/
theorem sparse_of_usable {margin : ℚ} {d₁ a₁ d₂ a₂ : ℕ}
    (usable : Usable B t m margin tHot w)
    (gx : Lists.Good B (queries B t w).1 margin d₁ a₁ xs)
    (gy : Lists.Good B (queries B t w).2 margin d₂ a₂ ys)
    (small : xs.length * ys.length * 2 ^ hot c n ≤ 2 ^ n) :
    eventProb (law c B t w xs ys Z T) {z | Nearest B t z} = 1 := by
  obtain ⟨x, hx, y, hy, _, near, _⟩ := usable.coefficients gx gy
  exact sparse_success small ⟨x, hx, y, hy, near⟩

/-- Uniform success on the two already correct lists. No split, preferred
order, cardinality estimate or duplicate-freeness proof is an input.
All nearest coefficients count, even when they differ from the fixed
minimizer used to establish the endpoints. -/
theorem success {ρ δ : ℝ} {coldSq : ℚ}
    (sched : Fits c ρ δ) (large : Large c n) (ind : LinearIndependent ℚ B.col)
    (hc : 0 < coldSq)
    (adm : Grid.Admissible (groupOf B) (cold c n) (Real.sqrt (coldSq : ℝ)))
    (hm : ‖origin t + (m : Ambient p)‖ ^ 2 = offset (groupOf B) (origin t))
    (usable : Usable B t m (tolerance c n coldSq) tHot w)
    (gx : Lists.Good B (queries B t w).1 (tolerance c n coldSq) (hot c n) (table n) xs)
    (gy : Lists.Good B (queries B t w).2 (tolerance c n coldSq) (hot c n) (table n) ys)
    (calls : Signed.Calls Z T) :
    7 / 24 ≤ eventProb (law c B t w xs ys Z T) {z | Nearest B t z} := by
  rcases le_or_gt (xs.length * ys.length * 2 ^ hot c n) (2 ^ n) with small | dense
  · rw [sparse_of_usable usable gx gy small]
    norm_num
  · have one := dense_alternative sched large ind hc adm hm usable gx gy calls dense
    have both := one.trans (dense_dominates (B := B) (t := t) (w := w) (Z := Z) (T := T) dense)
    simpa only [eventProb, ENNReal.toReal_div, ENNReal.toReal_ofNat] using
      ENNReal.toReal_mono (outerMeasure_ne_top _ _) both

#print axioms program
#print axioms law
#print axioms sparse_of_usable
#print axioms success

end CVPRelease.Orient
