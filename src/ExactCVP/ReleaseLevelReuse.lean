import ExactCVP.ReleaseGramScores
import ExactCVP.ReleaseCenterRAM

/-!
# Reading every sheared row from a single integer cache

The off-diagonal entries are formed by integer dot products. The old
pivots, the old target column and all lengths are shared between binary
matrices, including those drawn only once.
-/
namespace CVPRelease.LevelReuse
open Spec (Basis Coeff)
open CVP.BinaryFiber CVPBase RationalChart GramCore GramScale
open scoped Matrix

structure Cache (n : ℕ) where
  denominator : ℤ
  before : Fin n → ℤ
  entries : Fin n → Fin n → ℤ
  target : Fin n → ℤ

variable {m n d r : ℕ}

def extract (D : ℤ) (X : Data m n) (y : Column m) (s : Table m n) : Cache n where
  denominator := D
  before i := GramInteger.scale X s i.val i.isLt.le
  entries i j := dot (s.cols i) (X j)
  target i := dot (s.cols i) y

def prepare (A : Basis m n) (t : Fin m → ℚ) :=
  extract (Twice.inputDen A t) (columns A t) (rhs A t) (tab A t n)

def div (a b : ℤ) := Exact.div (Exact.integer a) (Exact.integer b)

theorem div_eq (a b : ℤ) : div a b = (a:ℚ)/b := by
  rw [div,Exact.div_eq,Exact.integer_eq,Exact.integer_eq]

variable {A : Basis m n} (t : Fin m → ℚ)

theorem raw (full : LinearIndependent ℚ A.col) (i : Fin n) :
    let C := prepare A t
    let e := C.entries i i
    0 < C.denominator ∧ 0 < C.before i ∧ 0 < e ∧
    (e:ℚ) / (C.before i * (C.denominator:ℚ)^2) = gsLengthSq A i ∧
    (C.target i:ℚ) / e = gsCoordinate A i t ∧
    ∀ j, (C.entries i j:ℚ) / e = gsCoeff A i j := by
  intro C e
  have hA := independent A t full
  have done := GramInteger.run_correct hA (rhs A t) le_rfl
  obtain ⟨len,cen,each⟩ := coefficients A t full i
  have hd : 0 < C.denominator := by
    change (0:ℤ) < Twice.inputDen A t
    rw [Twice.inputDen_eq]
    exact Int.natCast_pos.mpr (CVPBase.Distance.denominator_pos A t)
  have hp : 0 < C.before i := by
    rw [← Int.cast_pos (R := ℚ)]
    exact lt_of_lt_of_eq (GramInteger.prefix_pos hA i.isLt.le)
      (done.scale_eq i.isLt.le).symm
  refine ⟨hd,hp,(done.pivot i.isLt.le).diagonal_pos hA,?_,?_,?_⟩
  · rw [lengthData,GramInteger.lengthSq,Exact.div_eq,Exact.div_eq,
      Exact.mul_eq,Exact.integer_eq,Exact.integer_eq,Exact.integer_eq,
      div_div,Projector.squares_eq] at len
    simpa only [C,e,prepare,extract,pow_two,mul_one] using len
  · rw [centerData,GramInteger.coordinate,Exact.div_eq,Exact.integer_eq,Exact.integer_eq] at cen
    exact cen
  · intro j
    have h := each j
    rw [coeffData,GramInteger.coordinate,Exact.div_eq,Exact.integer_eq,Exact.integer_eq] at h
    exact h

theorem coeff_mul (A : Basis m n) (T : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    gsCoordinate A i ((A * (Int.castRingHom ℚ).mapMatrix T).col j) =
      ∑ k, gsCoeff A i k * (T k j:ℚ) := by
  change ((∑ a, rationalGS A i a * (∑ k, A a k * (T k j:ℚ))) / gsLengthSq A i) = _
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_mul, mul_div_right_comm]
  rfl

section Level
variable (C : Cache (15*d+r)) (M : Maps (15*d) r) (J : ℕ)
  (i j : Fin (15*d+r))

def divisor := C.entries i i * Shear.T M J i i
def initial := div (C.target i) (divisor C M J i)
def entry := div (dot (C.entries i) (fun k => Shear.T M J k j)) (divisor C M J i)
def square :=
  let a := Shear.T M J i i
  div (a*a*C.entries i i) (C.before i * (C.denominator*C.denominator))

def row (i j : Fin (15*d+r)) :=
  if i.val < j.val then entry C M J i j else Exact.zero

def variance (i : Fin (15*d+r)) (Q : ℚ) := Exact.div Q (square C M J i)

variable {B : Basis m (15*d+r)}

theorem transformed (x : Fin m → ℚ) :
    gsCoordinate (levelMatrix B M J) i x =
      gsCoordinate B i x / (Shear.T M J i i : ℚ) := by
  have hn : (Shear.T M J i i:ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Shear.T_diag_ne_zero M J i)
  rw [gsCoordinate,level_rationalGS,smul_dotProduct,smul_eq_mul,level_gsLengthSq,gsCoordinate,
    pow_two,mul_assoc,mul_div_mul_left _ _ hn,div_div, mul_comm (gsLengthSq B i)]

theorem read (full : LinearIndependent ℚ B.col) :
    let F := prepare B t
    let A' := levelMatrix B M J
    0 < divisor F M J i ∧
    initial F M J i = gsCoordinate A' i t ∧
    entry F M J i j = gsCoeff A' i j ∧
    square F M J i = gsLengthSq A' i := by
  intro F A'
  obtain ⟨_,_,pos,len,cen,coeff⟩ := raw t full i
  have delta : 0 < Shear.T M J i i := by
    rw [Shear.T_diag]
    exact Shear.factor_pos _ _
  refine ⟨mul_pos pos delta,?_,?_,?_⟩
  · rw [initial,div_eq,divisor,Int.cast_mul,← div_div,cen]
    exact (transformed M J i t).symm
  · dsimp only [A']
    rw [gsCoeff,transformed,levelMatrix_eq,coeff_mul,entry,div_eq,divisor,Int.cast_mul,
      ← div_div,dot_eq,Int.cast_sum,Finset.sum_div]
    refine congrArg (· / (Shear.T M J i i:ℚ)) (Finset.sum_congr rfl (fun k _ => ?_))
    rw [Int.cast_mul,mul_div_right_comm,coeff]
  · rw [level_gsLengthSq,← len,square,div_eq,Int.cast_mul,Int.cast_mul,Int.cast_mul,
      Int.cast_mul,pow_two,pow_two,mul_div_assoc]

end Level
#print axioms extract
#print axioms prepare
#print axioms row
#print axioms variance
#print axioms read
end CVPRelease.LevelReuse
