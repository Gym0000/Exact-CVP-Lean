module

public import CVP.Correction
public import CVP.MoveGeometry
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# From original integer coefficients to the Euclidean comparison

The ambient row count may differ from the rank. The geometric objects
below are used only in proofs. The algorithm compares integer keys.
-/

@[expose] public section
noncomputable section
namespace CVP.FixedMoves

open CVPBase.Distance MoveGeometry

abbrev Ambient (m : ℕ) := EuclideanSpace ℝ (Fin m)

variable {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (us : List (Fin n → ℤ)) (c u : Fin n → ℤ)

def point : Ambient m :=
  WithLp.toLp 2 fun i => ((B.mulVec (fun j => (c j : ℚ)) i : ℚ) : ℝ)

def residual : Ambient m := point B c - WithLp.toLp 2 (fun i => (t i : ℝ))

def lattice : Set (Ambient m) := Set.range (point B)

def vectors : Set (Ambient m) := point B '' {u | u ∈ 0 :: us}

/-- Closed-ball form of the table hypothesis, with a squared radius. -/
def Covers (R : ℝ) : Prop :=
  ∀ v ∈ lattice B, ‖v‖ ^ 2 ≤ R → Covered (vectors B us) v

theorem residual_injective (hB : LinearIndependent ℚ B.col) :
    Function.Injective (residual B t) := by
  intro a b h
  have hpt : point B a = point B b := sub_left_inj.mp h
  have he : B.mulVec (fun j => (a j : ℚ)) = B.mulVec (fun j => (b j : ℚ)) := by
    funext i
    exact Rat.cast_injective (α := ℝ) (congrArg (fun x : Ambient m => x i) hpt)
  have hc := Matrix.mulVec_injective_iff.mpr hB he
  exact funext fun j => Int.cast_injective (α := ℚ) (congrFun hc j)

theorem point_sub : point B (c - u) = point B c - point B u := by
  apply PiLp.ext
  intro i
  simp [point, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]

theorem point_neg : point B (-c) = -point B c := by
  apply PiLp.ext
  intro i
  simp [point, Matrix.mulVec, dotProduct]

theorem residual_move :
    residual B t (move c u) = residual B t c - (2 : ℝ) • point B u := by
  have h : point B (move c u) = point B c - (2 : ℝ) • point B u := by
    apply PiLp.ext
    intro i
    simp only [point, Matrix.mulVec, dotProduct, move, PiLp.toLp_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      mul_sub, Finset.sum_sub_distrib, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Rat.cast_ofNat,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [residual, residual, h, sub_right_comm]

theorem norm_residual_sq : ‖residual B t c‖ ^ 2 = (squared B t c : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [squared, residual, point, Matrix.mulVec, dotProduct, PiLp.sub_apply,
    Rat.cast_sum, Rat.cast_pow, Rat.cast_sub, Rat.cast_mul]

/-- A common denominator for the basis alone separates all nonzero
lattice vectors. No minimum-distance or shortest-vector oracle is used. -/
theorem lattice_gap {v : Ambient m} (hv : v ∈ lattice B) (hne : v ≠ 0) :
    1 / (denominator B 0 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by
  obtain ⟨a, rfl⟩ := hv
  have hp : 0 < (denominator B 0 : ℝ) := by exact_mod_cast denominator_pos B 0
  have he : residual B 0 a = point B a := by
    simp [residual]
    rfl
  have hk : (key B 0 a : ℝ) = (denominator B 0 : ℝ)^2 * ‖point B a‖ ^ 2 := by
    rw [← he, norm_residual_sq]
    exact_mod_cast key_eq B 0 a
  have pos : (0 : ℝ) < key B 0 a := by
    rw [hk]
    exact mul_pos (sq_pos_of_pos hp) (sq_pos_of_pos (norm_pos_iff.mpr hne))
  have hk' : (1 : ℤ) ≤ key B 0 a := Int.add_one_le_of_lt (by exact_mod_cast pos)
  rw [div_le_iff₀ (sq_pos_of_pos hp), mul_comm, ← hk]
  exact_mod_cast hk'

theorem best_vector :
    ∀ z ∈ vectors B us, ‖residual B t (advance B t us c)‖ ^ 2 ≤
      ‖residual B t c - (2 : ℝ) • z‖ ^ 2 := by
  rintro _ ⟨v, hv, rfl⟩
  rw [← residual_move, norm_residual_sq, norm_residual_sq]
  exact_mod_cast advance_le B t us c v hv

/-- The output of any successful capped run is stationary. The
tolerance is checked separately by the caller, after deduplication. -/
theorem corrected_outer {cap : ℕ} {out : Fin n → ℤ} {R Δ : ℝ}
    (hcov : Covers B us R) (hok : (correct B t us cap c).1 = some out)
    (hnear : ∀ v ∈ lattice B, ‖residual B t out‖^2 ≤ ‖residual B t out - v‖^2 + Δ)
    (htol : Δ ≤ R) :
    Cell (lattice B) (19 / 8) (residual B t out) := by
  obtain ⟨j, _, _, ⟨_, h⟩ | ⟨_, hfixed, h⟩⟩ := correct_spec B t us c cap
  · rw [h] at hok
    contradiction
  · rw [h] at hok
    obtain rfl := Option.some.inj hok
    have hb := best_vector B t us (walk B t us c j)
    rw [hfixed] at hb
    exact stopped_cell hcov hb hnear htol

end CVP.FixedMoves
