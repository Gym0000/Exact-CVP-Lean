import ExactCVP.ReleaseGramScale
import ExactCVP.ReleaseWeighAll

/-!
# Suffix weights and expansion coefficients with an integer projection table

A single common, possibly unreduced, denominator suffices for all scores.
The numerator is the ordinary integer squared-distance key on the stored
suffix, even for a target outside the original column span.
-/
namespace CVPRelease.GramScale

open CVPBase CVPBase.Distance RationalChart GramCore
open scoped Matrix
variable {m n k d l N : ℕ} (B : Spec.Basis m n) (t : Fin m → ℚ)

def array (k : ℕ) (r : Fin m) (j : Fin (n-k)) :=
  (tab B t k).cols (Pick.offset k j) r

def residual (k : ℕ) (z : Spec.Coeff (n-k)) : Column m :=
  fun r => dot (array B t k r) z - (tab B t k).target r

def numerator (k : ℕ) (z : Spec.Coeff (n-k)) : ℤ :=
  let a := residual B t k z
  dot a a

def fields (k : ℕ) (z : Spec.Coeff (n-k)) :=
  let D := common B t k
  (numerator B t k z, D*D)

theorem array_eq (hB : LinearIndependent ℚ B.col) (hk : k ≤ n)
    (r : Fin m) (j : Fin (n-k)) :
    (array B t k r j : ℚ) = common B t k * Projector.image B k r j := by
  rw [array,GramInteger.cast_apply,(scaled_table B t hB hk).2.1 j,Pi.smul_apply]
  rfl

theorem residual_eq (hB : LinearIndependent ℚ B.col) (hk : k ≤ n)
    (z : Spec.Coeff (n-k)) :
    GramCore.cast (residual B t k z) = (common B t k : ℚ) • suffixShift B k t z := by
  rw [Projector.suffixShift_image,Exact.point_eq]
  funext r
  rw [GramCore.cast_eq]
  simp only [residual,dot_eq,Int.cast_sub,Int.cast_sum,Int.cast_mul,array_eq B t hB hk,
    GramInteger.cast_apply (tab B t k).target, (scaled_table B t hB hk).2.2,
    Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Matrix.mulVec,dotProduct,mul_sub,
    Finset.mul_sum,mul_assoc]

theorem numerator_eq (hB : LinearIndependent ℚ B.col) (hk : k ≤ n)
    (z : Spec.Coeff (n-k)) :
    (numerator B t k z : ℚ) =
      (common B t k : ℚ)^2 * (suffixShift B k t z ⬝ᵥ suffixShift B k t z) := by
  rw [numerator,cast_dot,residual_eq B t hB hk,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul]
  ring

theorem scores (hB : LinearIndependent ℚ B.col) (hk : k ≤ n)
    (z : Spec.Coeff (n-k)) :
    0 < (fields B t k z).2 ∧
    ((fields B t k z).1:ℚ) / (fields B t k z).2 =
      Exact.dot (suffixShift B k t z) (suffixShift B k t z) := by
  have pos := (scaled_table B t hB hk).1
  refine ⟨mul_pos pos pos,?_⟩
  simp only [fields,numerator_eq B t hB hk,Exact.dot_eq,← pow_two]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by exact_mod_cast pos.ne'))

theorem values (C : Spec.Basis m (15*d+l)) (full : LinearIndependent ℚ C.col)
    (hk : k ≤ 15*d+l) (xs : Fin N → Spec.Coeff (15*d+l-k)) (f : Fin N → WeighAll.Fraction)
    (hf : ∀ i, (f i).num = (fields C t k (xs i)).1 ∧
      ((f i).den:ℤ) = (fields C t k (xs i)).2) :
    WeighAll.values f = RationalReader.score C t xs := by
  funext i
  rw [WeighAll.values, WeighAll.Fraction.eq, (hf i).1,
    ← Int.cast_natCast, (hf i).2]
  exact (scores C t full hk _).2

def lengthData (i : Fin n) :=
  let D := Exact.integer (Twice.inputDen B t)
  Exact.div (GramInteger.lengthSq (columns B t) (tab B t n) i) (Exact.mul D D)

def centerData (i : Fin n) :=
  GramInteger.coordinate (columns B t) (tab B t n) i (rhs B t)

def coeffData (i j : Fin n) :=
  GramInteger.coordinate (columns B t) (tab B t n) i (columns B t j)

theorem coefficients (hB : LinearIndependent ℚ B.col) (i : Fin n) :
    lengthData B t i = Projector.squares B i ∧
    centerData B t i = gsCoordinate B i t ∧
    ∀ j, coeffData B t i j = gsCoeff B i j := by
  obtain ⟨_,len,cen,each⟩ := (GramInteger.run_outputs (independent B t hB) (rhs B t)).1 i
  refine ⟨?_,?_,?_⟩
  · rw [lengthData,tab,Exact.div_eq,Exact.mul_eq,Exact.integer_eq,Int.cast_natCast,
      Twice.inputDen_eq, len,length, Projector.squares_eq, ← pow_two,
      mul_div_cancel_left₀ _ (pow_ne_zero _ (pos B t).ne')]
  · rw [centerData,tab,cen,vector,coordinate]
  · intro j
    rw [coeffData,tab,each,gsCoeff,point,coordinate]
    rfl

#print axioms fields
#print axioms lengthData
#print axioms centerData
#print axioms coeffData
#print axioms values
#print axioms coefficients
end CVPRelease.GramScale
