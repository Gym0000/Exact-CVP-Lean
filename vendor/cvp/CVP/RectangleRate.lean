module

public import CVP.RectangleWork
public import CVP.SearchBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closing the dense rectangle work estimate at the scheduled exponent

The favorable orientation is used only in the proof. The number of
blocks is rounded separately in every rectangle before summing. The
saving is used for the area term and may be dropped for padding.
-/

public section
noncomputable section
namespace CVP.Recombination
open Finset SameCode MoveGeometry Parameters
open scoped Classical Pointwise

theorem area_linear {A u v F N : ℕ} (hv : 0 < v) (dense : N ≤ u*v*F)
    (area : A*v^2 ≤ (N*F^2)^2) : A*v ≤ u*(N*F^5) := by
  apply Nat.le_of_mul_le_mul_right _ hv
  calc
    A*v*v = A*v^2 := by ring
    _ ≤ (N*F^2)^2 := area
    _ = N*(N*F^4) := by ring
    _ ≤ u*v*F*(N*F^4) := Nat.mul_le_mul_right _ dense
    _ = _ := by ring

theorem area_price {A P u v F N H T X a : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ P) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (area : A*v ≤ u*(N*F^5)) (per : P*v ≤ 2*H*F*u)
    (save : N*F^5*a ≤ X) (pad : H*F*T^2 ≤ X) :
    (2*v*(A+T^2*P))*a ≤ 6*u*X := by
  have h₁ := mul_le_mul_of_nonneg_right area ha
  have h₂ := mul_le_mul_of_nonneg_left save hu
  have h₃ := mul_le_mul_of_nonneg_right per (sq_nonneg T)
  have h₄ := mul_le_mul_of_nonneg_left pad hu
  have h₅ := mul_le_mul_of_nonneg_left ha' (mul_nonneg (mul_nonneg hp hv) (sq_nonneg T))
  linarith only [h₁,h₂,h₃,h₄,h₅]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] {L : AddSubgroup E} {U V S : Finset E}
    {u v : E} {D a : ℝ} {c : Schedule} {n : ℕ} {ρ δ : ℝ}

/-- Every label is included here, before taking the average over the
random offset. The bound is linear in the length of the split side. -/
theorem full_block_price (p : Fits c ρ δ) (B : (Fin n → ℤ) →+ E) (hB : B.range = L)
    (e : Endpoints L U V D a) (hu : ∀ x ∈ U, x-u ∈ L)
    (hv : ∀ y ∈ V, y-v ∈ L) (cell : ∀ x ∈ U, Cell (L:Set E) 3 x)
    (short : ShortCover L a (2^hot c n) S) (ha : 0 ≤ a)
    (len : #U ≤ 2^limit n) (dense : 2^n < #U * #V * 2^hot c n)
    (side : (perimeter U:ℝ) * #V ≤ 2*(3:ℝ)^((n:ℝ)/2)*(2:ℝ)^hot c n*#U)
    {t : ℝ} (ht : theta c ≤ t) :
    let T := 2^block n
    ((∑ i ∈ labels L U, triples L U T #V i : ℕ):ℝ) * (T:ℝ)^((3:ℝ)-t) ≤
      6 * (#U:ℝ) * (2:ℝ)^(n-hot c n) := by
  intro T
  have hT : 0 < T := by unfold T; positivity
  have tv : T ≤ #V := (p.integer n).block_fits len dense
  have harea := area_linear (hT.trans_le tv) dense.le (area_bound B hB e hu hv cell short ha)
  have bound := total_blocks hT tv hu
  have hb := (Nat.cast_le (α := ℝ)).mpr bound
  push_cast at hb
  have pT : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have tn : 0 ≤ t := p.theta_bounds.1.le.trans ht
  have shrink := Real.rpow_le_one_of_one_le_of_nonpos pT (neg_nonpos.mpr tn)
  have Tcast : (T:ℝ) = (2:ℝ)^block n := by unfold T; push_cast; rfl
  have save := p.area_term n ht
  have pad := p.padding_term n
  rw [← Tcast] at save pad
  rw [Nat.cast_sum,sub_eq_add_neg,Real.rpow_add (zero_lt_one.trans_le pT),show (T:ℝ)^(3:ℝ) = (T:ℝ)^3 by norm_num,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ (T:ℝ)^(-t))).trans
    (area_price (A := (area L U:ℝ)) (by positivity) (by positivity) (by positivity) (by positivity) shrink
      (by exact_mod_cast harea) side save pad)

end CVP.Recombination
