module

public import CVP.SmallRankWindow
public import CVPBase.Lattice.PrefixDeterminant
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Small-rank search from a rational rectangular basis

Use the orthogonalized columns computed by CVPBase. The target may
have a component outside their span. Its contribution is independent
of the coefficient vector. Only the adjacent-length condition remains
to be obtained from reduction.
-/

@[expose] public section
namespace CVP.SmallRank
open CVPBase CVPBase.Distance CVP.Candidates
open scoped Matrix

variable {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)

/-- The contribution from columns fixed earlier in the reverse search. -/
def later (z : Coeff n) (i : Fin n) : ℚ :=
  ∑ j, if i < j then (z j : ℚ) * gsCoeff B i j else 0

def along (z : Coeff n) (i : Fin n) : ℚ := (z i : ℚ) + later B z i

theorem columns (z : Coeff n) :
    (∑ j, (z j : ℚ) • B.col j) = ∑ i, along B z i • rationalGS B i := by
  have col (j : Fin n) : (z j : ℚ) • B.col j =
      (z j : ℚ) • rationalGS B j +
        ∑ i, (if i < j then (z j : ℚ) * gsCoeff B i j else 0) • rationalGS B i := by
    have e := (eq_sub_iff_add_eq.mp (rationalGS_eq_sub_sum B j)).symm
    rw [e, smul_add, Finset.smul_sum]
    congr 1
    rw [show Finset.Iio j = Finset.univ.filter (· < j) by ext; simp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp [mul_smul]
  simp_rw [col, along, add_smul, later, Finset.sum_smul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm (f := fun j i =>
    (if i < j then (z j : ℚ) * gsCoeff B i j else 0) • rationalGS B i)]

theorem ortho_square (a : Fin n → ℚ) :
    (∑ i, a i • rationalGS B i) ⬝ᵥ (∑ i, a i • rationalGS B i) =
      ∑ i, gsLengthSq B i * a i ^ 2 := by
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_dotProduct, dotProduct_sum, Finset.sum_eq_single i]
  · rw [dotProduct_smul, smul_eq_mul, smul_eq_mul, gsLengthSq]
    ring
  · intro j _ ne
    rw [dotProduct_smul, rationalGS_orthogonal B ne.symm, smul_zero]
  · simp

def Adjacent : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → gsLengthSq B i ≤ 2 * gsLengthSq B j

variable (hB : LinearIndependent ℚ B.col) (adj : Adjacent B)

def triangular (hB : LinearIndependent ℚ B.col) (adj : Adjacent B) : Triangular n where
  weight := gsLengthSq B
  center i z := gsCoordinate B i t - later B z i
  positive := (linearIndependent_iff_gsLengthSq_pos B).mp hB
  adjacent := adj
  suffix i x y h := by
    apply congrArg (gsCoordinate B i t - ·)
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · rw [h j hij]
    · simp [hij]

def constantPart : ℚ := t ⬝ᵥ t - ∑ i, gsLengthSq B i * (gsCoordinate B i t)^2

theorem squared_eq (z : Coeff n) :
    squared B t z = (∑ i, term (triangular B t hB adj) z i) + constantPart B t := by
  let v := ∑ i, (z i : ℚ) • B.col i
  have first : squared B t z = (v-t) ⬝ᵥ (v-t) := by
    simp only [squared, dotProduct, v, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.col_apply, sq]
    simp only [mul_comm (z _ : ℚ)]
  have prod : v ⬝ᵥ t = ∑ i, along B z i * (gsLengthSq B i * gsCoordinate B i t) := by
    unfold v
    rw [columns, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_dotProduct, smul_eq_mul, gsCoordinate, mul_div_cancel₀ _
      (((linearIndependent_iff_gsLengthSq_pos B).mp hB i).ne')]
  have vv : v ⬝ᵥ v = ∑ i, gsLengthSq B i * along B z i ^ 2 := by
    unfold v
    rw [columns, ortho_square]
  rw [first, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm t v, vv, prod,
    constantPart]
  rw [show ∀ a b c d e : ℚ, a-b-(b-c) = d+(c-e) ↔ a-b-b+e = d from
    fun _ _ _ _ _ => by constructor <;> intro h <;> linarith]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [term, triangular, along]
  ring

theorem represents : Represents (triangular B t hB adj) B t := by
  intro x y
  rw [squared_eq B t hB adj x, squared_eq B t hB adj y, add_le_add_iff_right]

theorem reduced_solution :
    let T := triangular B t hB adj
    (enumerateWith T localRadius n 0).length =
      (∏ j ∈ Finset.range n, (2*2^(j/2) + 1)) ∧
    (∀ z, Closest B t z → z ∈ enumerateWith T localRadius n 0) ∧
    ∃ a, solveWith T B t localRadius = some a ∧ Closest B t a :=
  solve_tight _ _ _ (represents B t hB adj)

end CVP.SmallRank
