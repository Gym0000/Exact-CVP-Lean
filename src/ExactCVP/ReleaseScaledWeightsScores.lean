import ExactCVP.ReleaseWeightJoin
import ExactCVP.ReleaseGramRebase
import ExactCVP.ReleaseEndLeaf

/-!
# Signed scores with one resident scale

The physical numerator is the sum of squared integer residuals. The pair
keeps the square of the supplied scale even for a zero numerator. All
identities are indexed by child ID, with no restriction on repeated rows.
-/

namespace CVPRelease.ScaledWeights

open GramCore (Data Column)
open Spec (Basis Coeff)
open RationalChart CVPBase
open WeighAll (Fraction)
open scoped Matrix

variable {m h N l k d r : ℕ} {U : Split.IntTable m h} {v : Column m} {S : ℤ}
    {B : Basis m h} {t : Fin m → ℚ}

/-- A common scale for a row-major rectangular array and its target. -/
structure Common (U : Split.IntTable m h) (v : Column m) (S : ℤ)
    (B : Basis m h) (t : Fin m → ℚ) : Prop where
  pos : 0 < S
  matrix : QueryRAM.Represents U S B
  target : GramCore.cast v = (S : ℚ) • t

def residual (U : Split.IntTable m h) (v : Column m) (z : Coeff h) : Column m :=
  fun i => GramCore.dot (U i) z - v i

def numerator (U : Split.IntTable m h) (v : Column m) (z : Coeff h) : ℤ :=
  GramCore.dot (residual U v z) (residual U v z)

theorem score_eq (U : Split.IntTable m h) (v : Column m) (z : Coeff h) :
    ScoreRAM.score U v z = numerator U v z := by
  simp only [ScoreRAM.score, ScoreRAM.square, ScoreRAM.dot, numerator, residual,
    GramCore.dot_eq, pow_two]

/-- These are the unreduced fields passed from the signed pack to WeighAll. -/
def fractions (U : Split.IntTable m h) (v : Column m) (Z : Split.IntTable N h)
    (S : ℤ) (i : Fin N) : Fraction :=
  let d := (S*S).toNat
  if hd : 0 < d then ⟨numerator U v (Z i), d, hd⟩ else ⟨numerator U v (Z i), 1, Nat.zero_lt_one⟩

theorem fraction_num (U : Split.IntTable m h) (v : Column m) (Z : Split.IntTable N h)
    (S : ℤ) (i : Fin N) : (fractions U v Z S i).num = numerator U v (Z i) := by
  simp only [fractions]
  split <;> rfl

theorem denominator (U : Split.IntTable m h) (v : Column m) (Z : Split.IntTable N h)
    (hs : 0 < S) (i : Fin N) :
    ((fractions U v Z S i).den : ℤ) = S*S := by
  have pos := mul_pos hs hs
  simp only [fractions, dite_eq_left (show 0 < (S*S).toNat by omega)]
  exact Int.toNat_of_nonneg pos.le

theorem Common.residual_eq (c : Common U v S B t) (z : Coeff h) :
    GramCore.cast (residual U v z) = (S : ℚ) • (Exact.point B z - t) := by
  rw [Exact.point_eq, GramCore.cast_eq]
  funext i
  simp only [residual, GramCore.dot_eq, Int.cast_sub, Int.cast_sum, Int.cast_mul, c.matrix i,
    GramInteger.cast_apply v, c.target, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, mul_sub, Finset.mul_sum, mul_assoc]

theorem Common.numerator_eq (c : Common U v S B t) (z : Coeff h) :
    (numerator U v z : ℚ) =
      (S : ℚ)^2 * Exact.dot (Exact.point B z - t) (Exact.point B z - t) := by
  rw [numerator, GramCore.cast_dot, c.residual_eq, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, Exact.dot_eq, pow_two, mul_assoc]

theorem Common.score (c : Common U v S B t) (z : Coeff h) :
    (ScoreRAM.score U v z : ℚ) / ((S*S : ℤ) : ℚ) =
      Exact.dot (Exact.point B z - t) (Exact.point B z - t) := by
  rw [score_eq, c.numerator_eq, Int.cast_mul, ← pow_two]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (Int.cast_ne_zero.mpr c.pos.ne'))

theorem Common.value (c : Common U v S B t) (Z : Split.IntTable N h) (i : Fin N) :
    WeighAll.values (fractions U v Z S) i =
      Exact.dot (Exact.point B (Z i) - t) (Exact.point B (Z i) - t) := by
  rw [WeighAll.values, Fraction.eq, ← Int.cast_natCast, denominator U v Z c.pos,
    ← c.score, score_eq, fraction_num]

/-- Identify the projection at the requested cut on the current basis. -/
theorem at_cut {X : Data m l} {y : Column m} {D : ℤ} {A : Basis m l}
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col) (hk : k ≤ l) :
    Common (GramRebase.projected X y k) (GramCore.run X y k).target (GramRebase.scale X y D k)
      (Projector.image A k) (projectOff A k t) := by
  obtain ⟨pos, mat, tgt⟩ := rep.at_cut full hk
  exact ⟨pos, mat, tgt⟩

theorem cut_score {X : Data m l} {y : Column m} {D : ℤ} {A : Basis m l}
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col) (hk : k ≤ l)
    (z : Coeff (l-k)) :
    let S := GramRebase.scale X y D k
    (ScoreRAM.score (GramRebase.projected X y k) (GramCore.run X y k).target z : ℚ) /
      ((S*S : ℤ) : ℚ) = Exact.dot (suffixShift A k t z) (suffixShift A k t z) := by
  intro S
  rw [Projector.suffixShift_image]
  exact (at_cut rep full hk).score z

theorem values {A : Basis m (15*d+r)} {M : Split.IntTable m (15*d+r-k)}
    (c : Common M v S (Projector.image A k) (projectOff A k t))
    (Z : Split.IntTable N (15*d+r-k)) :
    WeighAll.values (fractions M v Z S) = RationalReader.score A t Z := by
  funext i
  rw [c.value, RationalReader.score, Projector.suffixShift_image]

#print axioms residual
#print axioms numerator
#print axioms fractions
#print axioms fraction_num
#print axioms denominator
#print axioms score_eq
#print axioms Common.residual_eq
#print axioms Common.numerator_eq
#print axioms Common.score
#print axioms Common.value
#print axioms at_cut
#print axioms cut_score
#print axioms values

end CVPRelease.ScaledWeights
