import CVP.CircleKeys
import CVP.PowerSlack
import CVP.TreeInventory
import ExactCVP.ReleaseSlackBounds

/-!
# Shifted Gaussian mass bounds for an averaging tree

The same shear controls the child levels, the half-widths used to load
keys, and the leaves. All three estimates use a common relative error,
so its propagation depends only on the height of the remaining tree.
The auxiliary chain has exact mass at every width.
-/

namespace CVPRelease.Slack

open CVP CVP.BinaryFiber CVP.CircleKeys CVP.ParityLift CVP.RankGap

variable {E : Type*} [NormedAddCommGroup E] (L : AddSubgroup E)
    {d m : ℕ} (e : L ≃+ ((Fin (15 * d) ⊕ Fin m) → ℤ)) (M : Maps (15 * d) m)

/-- Two-sided comparison at every translate, with the index taken inside L
and the mass taken in the ambient space E. -/
def MassBounds (A : AddSubgroup L) (w ε : ℝ) : Prop :=
  ∀ y : E,
    (1 - ε) * shifted L w y ≤ (A.index : ℝ) * shifted (A.map L.subtype) w y ∧
    (A.index : ℝ) * shifted (A.map L.subtype) w y ≤ (1 + ε) * shifted L w y

/-- The three uses of Gaussian flatness and the cost at each subtree height.
The extra upper factor pays for the comparison of key masses. -/
structure TreeBounds (J : ℕ) (s ε : ℝ) : Prop where
  next_mass : ∀ j, j < J → MassBounds L (level e M (j + 1)) (r s j) ε
  key_mass : ∀ j, 1 ≤ j → j < J → MassBounds L (level e M j) (r s (j + 1) / 2) ε
  leaf_mass : MassBounds L (level e M J) (r s J) ε
  nonneg : 0 ≤ ε
  scaled : ∀ h, h ≤ J → (2 : ℝ) ^ h * ε ≤ 1 / 4
  propagated : ∀ h, h ≤ J →
    3 / 4 ≤ (1 - ε) ^ (2 ^ h - 1 : ℕ) ∧
    (1 + ε) ^ (2 ^ h - 1 : ℕ) * (1 + ε) ≤ 4 / 3

section Main

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]
    {J j : ℕ} {s w : ℝ}

/-- Flatten the circular chain at any admissible width up to depth J.
The good-shear hypothesis is shared by all levels, widths and translates. -/
theorem uniform_mass (hJ : 4 ≤ J) (hd : 8 * (J + 1) ≤ d) (hs : 0 < s)
    (good : M ∉ BinaryShear.bad L e s (defect d))
    (hj : j ≤ J) (hw : (2 : ℝ) ^ ((j - 1) / 3) * s ≤ w) :
    MassBounds L (level e M j) w (zeta J d) := by
  intro y
  obtain ⟨hl, hu⟩ := CircleKeys.simultaneous L e M hs good j hw y
  obtain ⟨lo, hi⟩ := defect_power_bounds hJ hd hj
  have hmass := GaussianMass.shift_nonneg L w y
  exact ⟨(mul_le_mul_of_nonneg_right lo hmass).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right hi hmass)⟩

/-- A single good shear gives every comparison needed by the tree,
including the root step at width s and the nonroot key loads. -/
theorem tree_bounds (hJ : 4 ≤ J) (hd : 8 * (J + 1) ≤ d) (hs : 0 < s)
    (good : M ∉ BinaryShear.bad L e s (defect d)) :
    TreeBounds L e M J s (zeta J d) where
  next_mass j hj := uniform_mass L e M hJ hd hs good (Nat.succ_le_of_lt hj)
    (two_pow_mul_le_r hs (by omega))
  key_mass j hj hjJ := by
    rw [key_width s hj]
    exact uniform_mass L e M hJ hd hs good hjJ.le (two_pow_mul_le_r hs (by omega))
  leaf_mass := uniform_mass L e M hJ hd hs good le_rfl (two_pow_mul_le_r hs (by omega))
  nonneg := zeta_nonneg J d
  scaled _ hh := scaled_zeta_le_quarter hd hh
  propagated _ hh := propagated_bounds hd hh

end Main

section Auxiliary

variable (e₀ : L ≃+ ((Fin (15 * 0) ⊕ Fin m) → ℤ)) (M₀ : Maps (15 * 0) m)

/-- The auxiliary chain has zero error for arbitrary levels and widths. -/
theorem uniform_mass_aux (j : ℕ) (w : ℝ) : MassBounds L (level e₀ M₀ j) w 0 := by
  intro y
  rw [CircleKeys.exact_aux L e₀ M₀ j w y]
  simp

/-- The auxiliary tree has the same interface for every depth and base
width. It needs neither a shear test nor a lower bound on the dimension. -/
theorem tree_bounds_aux (J : ℕ) (s : ℝ) : TreeBounds L e₀ M₀ J s 0 where
  next_mass j _ := uniform_mass_aux L e₀ M₀ (j + 1) _
  key_mass j _ _ := uniform_mass_aux L e₀ M₀ j _
  leaf_mass := uniform_mass_aux L e₀ M₀ J _
  nonneg := le_rfl
  scaled h _ := by
    rw [(BilinearError.zero_error_exact h 0 rfl).1]
    norm_num
  propagated h _ := by
    obtain ⟨_, hl, hu⟩ := BilinearError.zero_error_exact h 0 rfl
    rw [hl, hu]
    norm_num

end Auxiliary

end CVPRelease.Slack
