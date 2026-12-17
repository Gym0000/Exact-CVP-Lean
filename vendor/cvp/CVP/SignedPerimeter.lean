module

public import CVP.RectangleArea
public import CVP.DyadicMass
public import CVP.RankSchedule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Both orientations of the dense search

The four signed products use one cover.  Choosing the favorable side is
an argument about the cost bound. Neither sumset needs to be enumerated
by the algorithm in order to decide which direction to run.
-/

@[expose] public section
noncomputable section
namespace CVP.Recombination
open SameCode MoveGeometry Parameters Finset
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] {L : AddSubgroup E} {U V S : Finset E} {n F : ℕ} {u v : E} {D a : ℝ}

def perimeter (U : Finset E) := #(U+U) + #(U-U)

theorem signed_product (B : (Fin n → ℤ) →+ E) (hB : B.range = L)
    (e : Endpoints L U V D a) (hu : ∀ x ∈ U, x-u ∈ L) (hv : ∀ y ∈ V, y-v ∈ L)
    (short : ShortCover L a F S) (ha : 0 ≤ a) :
    perimeter U * perimeter V ≤ 4 * 3^n * F^2 := by
  obtain ⟨pp,mp⟩ := two_counts B hB e short ha hu hv
  have pm : #(U+U) * #(V-V) ≤ 3^n * F^2 :=
    modular_count B hB e short ha (.inr ⟨rfl,rfl⟩) (differences_sum hu) (differences_sub hv)
  have mm : #(U-U) * #(V-V) ≤ 3^n * F^2 :=
    modular_count B hB e short ha (.inr ⟨rfl,rfl⟩) (differences_sub hu) (differences_sub hv)
  unfold perimeter
  rw [add_mul,mul_add,mul_add,mul_assoc 4]
  omega

theorem orientation {p q u v D : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ D)
    (bound : p*q ≤ 4*D^2) :
    p*v ≤ 2*D*u ∨ q*u ≤ 2*D*v := by
  by_contra! bad
  have cmp := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos bad.1.le bad.2
    (by positivity) (by linarith [show 0 ≤ 2*D*u by positivity])
  linarith only [cmp,mul_le_mul_of_nonneg_right bound (mul_nonneg hu hv)]

theorem exists_orientation (B : (Fin n → ℤ) →+ E) (hB : B.range = L)
    (e : Endpoints L U V D a) (hu : ∀ x ∈ U, x-u ∈ L) (hv : ∀ y ∈ V, y-v ∈ L)
    (short : ShortCover L a F S) (ha : 0 ≤ a) :
    (perimeter U:ℝ) * #V ≤ 2*(3:ℝ)^((n:ℝ)/2)*F*#U ∨
    (perimeter V:ℝ) * #U ≤ 2*(3:ℝ)^((n:ℝ)/2)*F*#V := by
  have hr : (perimeter U:ℝ)*perimeter V ≤ 4*(3:ℝ)^n*F^2 := by
    exact_mod_cast signed_product B hB e hu hv short ha
  rw [mul_assoc 2 _ (F:ℝ)]
  apply orientation (by positivity) (by positivity) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3),
    Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num), Real.rpow_natCast,← mul_assoc]
  exact hr

omit [DecidableEq E] in
/-- In squared length units the cold error budget is a = 3 b s².
The older general cover with budget b suffices since 100000 b ≤ d₊. -/
theorem v03_cover (L : AddSubgroup E) [DiscreteTopology L] [FiniteDimensional ℝ E]
    {c : Schedule} (p : IntegerBounds c n) {s : ℝ} (hs : 0 < s)
    (hg : GaussianMass.logRatio L s ≤ 17*(cold c n:ℝ)) :
    ∃ S, ShortCover L (3*(Parameters.labels c n:ℝ)*s^2) (2^hot c n) S := by
  have pos := RankGap.mass_pos (GaussianMass.finite_mass L hs)
  have half := RankGap.mass_pos (GaussianMass.finite_mass L (half_pos hs))
  have le : 17*(cold c n:ℝ) ≤ ((25*Parameters.labels c n:ℕ):ℝ) := by
    exact_mod_cast (show 17*cold c n ≤ 25*Parameters.labels c n by have := p.direct; omega)
  have b := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
    (div_pos pos half)).mp (hg.trans le)
  rw [Real.rpow_natCast, div_le_iff₀ half] at b
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hk := (div_lt_iff₀ hlog).mp kappa_bounds.2
  have scale : Real.pi / s^2 * (3*(Parameters.labels c n:ℝ)*s^2) ≤
      1500 * (Parameters.labels c n:ℝ) * Real.log 2 := by
    rw [← mul_assoc, div_mul_eq_mul_div, div_mul_cancel₀ _ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right
      (show 3*Real.pi ≤ 1500*Real.log 2 by linarith) (Nat.cast_nonneg (Parameters.labels c n))]
  obtain ⟨S,hS⟩ := cover_of_one L hs b scale
  exact ⟨S,hS.cover,hS.bound.trans (Nat.pow_le_pow_right (by decide) p.nested.1)⟩

end CVP.Recombination
