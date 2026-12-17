module

public import CVP.GaussianLift
public import CVP.SearchBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common exceptional set for the doubling chain -/

@[expose] public section
noncomputable section
namespace CVP.ParityLift
open RankGap GaussianMass BinaryFiber BinaryShear Parameters

def defect (d : ℕ) := expTwo (-(d:ℝ)/2)

theorem defect_bounds (d : ℕ) : 0 < defect d ∧ defect d ≤ 1 :=
  ⟨expTwo_pos _, Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)])⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : AddSubgroup E) [DiscreteTopology L]
    {d m : ℕ} {s : ℝ}

/-- The binary matrix uses 15d rows. Every larger-width test shares
the event below. No union bound in the depth or in the shifts. -/
theorem exceptional_fraction (e : L ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ))
    (hs : 0 < s) (h : 16*(d:ℝ) ≤ logRatio L s) :
    ((bad L e s (defect d)).card:ℝ) / Fintype.card (Maps (15*d) m) ≤ defect d := by
  have ps := mass_pos (finite_mass L hs)
  have ph := mass_pos (finite_mass L (half_pos hs))
  have bound : expTwo (16*(d:ℝ)) ≤ mass (L:Set E) s / mass (L:Set E) (s/2) := by
    refine (expTwo_le h).trans_eq ?_
    rw [expTwo,logRatio,Real.rpow_logb (by norm_num) (by norm_num) (div_pos ps ph)]
  refine failure_fraction L e hs (defect_bounds d).1 ?_
  rw [div_le_iff₀ ps]
  have pow : (2:ℝ)^(15*d) = (defect d)^2 * expTwo (16*(d:ℝ)) := by
    rw [defect, sq, ← expTwo_add, ← expTwo_add, ← expTwo_nat]
    push_cast
    congr 1
    ring
  rw [pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ ph).mp bound) (sq_nonneg _)

/-- j constraints have made at most ceil(j/3) circuits. The deterministic
conditions are stated for every step of a supplied chain. -/
theorem simultaneous (e : L ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ))
    (hs : 0 < s) {M : Maps (15*d) m} (good : M ∉ bad L e s (defect d))
    (j : ℕ) (A : AddSubgroup L) (deep : ∀ z : L, (2^((j+2)/3):ℕ) • z ∈ A)
    (sub : (test L e M).ker ≤ parity A) {w : ℝ} (hw : (2:ℝ)^((j-1)/3)*s ≤ w)
    (y : E) :
    (1-defect d)^((j+2)/3) * shifted L w y ≤ A.index * shifted (A.map L.subtype) w y ∧
    (A.index:ℝ) * shifted (A.map L.subtype) w y ≤ (1+defect d)^((j+2)/3) * shifted L w y := by
  refine good_shear L e hs (defect_bounds d).1.le (defect_bounds d).2 good _ A deep sub ?_ y
  rwa [show (j+2)/3-1 = (j-1)/3 by omega]

end CVP.ParityLift
