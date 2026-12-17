import ExactCVP.ReleaseForestCostCall

/-!
# Bounding all scalar reservations from the initial data

The auxiliary shear is identity. Its squared widths are just the chosen
variance divided by entries of the original Gram–Schmidt length array.
The array only loses a prefix. We use the existing rational bit-growth
results without propagating any sampled coefficient estimates.
-/

namespace CVPRelease.ForestCost

open CVP CVP.Parameters RationalChart Spine

/-- A single additive variance increment per successor, and one final
window computation. W bounds the initial variance and squared lengths. -/
def widthBudget (n r W : ℕ) :=
  2 * W + (r+1) * (Regime.height n + 4 * Regime.logarithm n + 4)

theorem widthBudget_eq (n r W : ℕ) :
    widthBudget n r W = 2 * W + (r+1) * Spine.growth n := by
  rw [widthBudget, Regime.height_eq, Regime.logarithm_eq, Spine.growth_eq]
  rfl

namespace Call

variable {p n f W V : ℕ} (C : Call p)

/-- Width computed before recursion, using only the original search input. -/
def inputBits :=
  max 1 (max (ScalarBounds.ratBits C.variance)
    (RationalReader.maximum fun i => ScalarBounds.ratBits (Projector.squares C.basis i)))

theorem inputBits_spec :
    1 ≤ C.inputBits ∧ Fits C.inputBits C.variance ∧
    ∀ i, Fits C.inputBits (Projector.squares C.basis i) := by
  refine ⟨le_max_left .., CenterBits.fits_iff.mpr ((le_max_left ..).trans (le_max_right ..)), ?_⟩
  intro i
  exact CenterBits.fits_iff.mpr ((RationalReader.le_maximum
    (fun j => ScalarBounds.ratBits (Projector.squares C.basis j)) i).trans
      ((le_max_right ..).trans (le_max_right ..)))

theorem inputBits_le (li : LinearIndependent ℚ C.basis.col)
    (ha : ∀ i j, Fits W (C.basis i j)) (hv : Fits V C.variance) :
    C.inputBits ≤ 1 + V + (p + C.rank + W + 2)^4 := by
  refine max_le (by omega) (max_le ((CenterBits.fits_iff.mp hv).trans (by omega)) ?_)
  apply LevelBits.maximum_le
  intro i
  rw [Projector.squares_eq]
  exact (CenterBits.fits_iff.mp (ProjectionBits.gsLengthSq_fits li ha i)).trans
    ((ProjectionBits.poly_le_fourth ..).trans (Nat.le_add_left ..))

theorem width_le (hn : 0 < n) (hw : 1 ≤ W)
    (hx : ∀ i, Fits W (Projector.squares C.basis i)) (hv : Fits V C.variance) :
    C.width n ≤ V + Spine.growth n + W := by
  have hi : (C.step n).index ≤ Pick.count n :=
    (Pick.choose_min (Projector.squares C.basis) C.variance hn).2.1
  have hq : Fits (V + Spine.growth n) (C.scale n) := (hv.windows hi).1
  unfold width
  apply CenterBits.widthBits_le
  intro i
  rw [widthSq_eq, ← Projector.squares_eq]
  by_cases hz : Projector.squares C.basis (i.castLE (C.cut_le n)) = 0
  · rw [hz, div_zero]
    exact (show Fits 1 0 by unfold Spine.Fits; decide).mono (hw.trans (Nat.le_add_left ..))
  · exact LevelBits.div_fits hq (hx _) hz

theorem child_bits {u : ℚ} (hn : 0 < n) (hV : W ≤ V)
    (hx : ∀ i, Fits W (Projector.squares C.basis i)) (hv : Fits V C.variance)
    (move : (C.step n).variance = some u) :
    Fits (V + Spine.growth n) u ∧
      ∀ i, Fits W (Projector.squares (C.child n u).basis i) := by
  have ht : C.cut n < C.rank := Nat.sub_pos_iff_lt.mp (Nat.pos_of_ne_zero fun h =>
    Option.some_ne_none u (move.symm.trans ((C.stopped n).mpr h)))
  have hi : (C.step n).index ≤ Pick.count n :=
    (Pick.choose_min (Projector.squares C.basis) C.variance hn).2.1
  have he := Pick.afterCut_some (Projector.squares C.basis) C.variance n (C.step n).index ht
  constructor
  · rw [Option.some.inj (move.symm.trans he)]
    exact hv.next ((hx _).mono hV) hi
  · intro i
    change Fits W (Projector.squares (Projector.image C.basis (C.cut n)) i)
    rw [Projector.squares_image]
    exact hx _

/-- The width exponent uses the number of columns still available for
strict rank drops. The fuel can exceed this number by any amount. -/
theorem peak_le (hm : C.rank ≤ n) (hp : 0 < C.variance) (hw : 1 ≤ W) (hV : W ≤ V)
    (hx : ∀ i, Fits W (Projector.squares C.basis i)) (hv : Fits V C.variance) :
    peak n f C ≤ V + (C.out n + 1) * Spine.growth n + W := by
  induction f generalizing C V with
  | zero => exact Nat.zero_le _
  | succ f ih =>
    cases move : (C.step n).variance with
    | none =>
      rw [peak, move]
      exact Nat.zero_le _
    | some u =>
      obtain ⟨ho, hu, _, drop⟩ := C.progress hm hp move
      have hn := ho.trans_le ((C.out_le n).trans hm)
      obtain ⟨hv', hx'⟩ := C.child_bits hn hV hx hv move
      have tail := ih (C.child n u) ((C.out_le n).trans hm) hu
        (hV.trans (Nat.le_add_right ..)) hx' hv'
      have cur := (C.child n u).width_le hn hw hx' hv'
      have more := Nat.mul_le_mul_right (Spine.growth n)
        (show (C.child n u).out n + 1 ≤ C.out n from drop)
      have extra := Nat.le_mul_of_pos_left (Spine.growth n) ho
      rw [C.peak_step move, Nat.succ_mul (C.out n)]
      exact max_le (by omega) (by omega)

theorem peak_input (hm : C.rank ≤ n) (hp : 0 < C.variance) (f : ℕ) :
    peak n f C ≤ widthBudget n (C.out n) C.inputBits := by
  obtain ⟨h1, hv, hx⟩ := C.inputBits_spec
  rw [widthBudget_eq]
  have h := C.peak_le (f := f) hm hp h1 le_rfl hx hv
  omega

/-- Closed polynomial bound in the original field widths. Only this
conversion from entry sizes to squared lengths uses independence. -/
theorem peak_polynomial (hm : C.rank ≤ n) (hp : 0 < C.variance)
    (li : LinearIndependent ℚ C.basis.col)
    (ha : ∀ i j, Fits W (C.basis i j)) (hv : Fits V C.variance) (f : ℕ) :
    peak n f C ≤ 2 * (1 + V + (p + C.rank + W + 2)^4) +
      (C.out n + 1) * (24 * ell n ^ 4 + 4 * ell n + 4) := by
  refine (C.peak_input hm hp f).trans ?_
  rw [widthBudget_eq, Spine.growth_eq]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (C.inputBits_le li ha hv)) _

end Call

#print axioms widthBudget
#print axioms Call.inputBits
#print axioms Call.width_le
#print axioms Call.child_bits
#print axioms Call.peak_le
#print axioms Call.peak_input
#print axioms Call.peak_polynomial
#print axioms widthBudget_eq
#print axioms Call.inputBits_spec
#print axioms Call.inputBits_le

end CVPRelease.ForestCost
