import ReleaseSpec

/-!
# Recovering exact shortest vectors by rational metric approximation

The concrete tolerance below is computed from one nonzero reference
coefficient. Ties may disappear and no converse is needed.
-/
namespace CVPRelease.SquareBridge
open CVPBase.Distance

theorem exact_svp_perturbation_sound {m n : ℕ} (B : Spec.Basis m n) (Q : Spec.Basis n n)
    (z₀ : Spec.Coeff n) (hz₀ : z₀ ≠ 0) (ε : ℚ) (hε0 : 0 ≤ ε)
    (hε_small : ε * (squared B 0 z₀ + 1 / ((denominator B 0 : ℚ) ^ 2)) <
      1 / ((denominator B 0 : ℚ) ^ 2))
    (happrox : ∀ y : Spec.Coeff n,
      (1 - ε) * squared B 0 y ≤ squared Q 0 y ∧ squared Q 0 y ≤ squared B 0 y) :
    ∀ z : Spec.Coeff n, Spec.Shortest Q z → Spec.Shortest B z := by
  let d2 : ℚ := (denominator B 0 : ℚ) ^ 2
  let δ₀ : ℚ := 1 / d2
  have hd_pos : 0 < d2 := by
    have := denominator_pos B 0
    dsimp [d2]
    positivity
  have hδ_pos : 0 < δ₀ := div_pos one_pos hd_pos
  have hgap : ∀ u v : Spec.Coeff n, squared B 0 u < squared B 0 v →
      squared B 0 u + δ₀ ≤ squared B 0 v := by
    intro u v huv
    have hkey_lt : key B 0 u < key B 0 v := (key_lt_iff B 0 u v).mpr huv
    have hkey_le : (key B 0 u : ℚ) + 1 ≤ (key B 0 v : ℚ) := by
      exact_mod_cast Int.add_one_le_of_lt hkey_lt
    rw [key_eq, key_eq] at hkey_le
    have hdiv := div_le_div_of_nonneg_right hkey_le hd_pos.le
    simpa only [d2, δ₀, add_div, mul_div_cancel_left₀ _ hd_pos.ne'] using hdiv
  have h1mε : 0 < 1 - ε := by
    have hBz0_nn : 0 ≤ squared B 0 z₀ := by
      unfold squared; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hεδ : ε * δ₀ < 1 * δ₀ := by
      calc ε * δ₀ ≤ ε * (squared B 0 z₀ + δ₀) :=
            mul_le_mul_of_nonneg_left (by linarith) hε0
        _ < δ₀ := hε_small
        _ = 1 * δ₀ := (one_mul δ₀).symm
    have : ε < 1 := lt_of_mul_lt_mul_right hεδ hδ_pos.le
    linarith
  rintro z ⟨hz, hQmin⟩
  refine ⟨hz, fun y hy => ?_⟩
  by_contra hnot
  have hlt : squared B 0 y < squared B 0 z := lt_of_not_ge hnot
  let w : Spec.Coeff n := if squared B 0 y ≤ squared B 0 z₀ then y else z₀
  have hw_ne : w ≠ 0 := by dsimp [w]; split_ifs <;> assumption
  have hw_le_z0 : squared B 0 w ≤ squared B 0 z₀ := by
    dsimp [w]; split_ifs with h
    · exact h
    · exact le_rfl
  have hw_lt_z : squared B 0 w < squared B 0 z := by
    dsimp [w]; split_ifs with h
    · exact hlt
    · exact (lt_of_not_ge h).trans hlt
  have hstep1 : squared B 0 w + δ₀ ≤ squared B 0 z := hgap w z hw_lt_z
  have hQz_ge : (1 - ε) * (squared B 0 w + δ₀) ≤ squared Q 0 z :=
    (mul_le_mul_of_nonneg_left hstep1 h1mε.le).trans (happrox z).1
  have hQw_le : squared Q 0 w ≤ squared B 0 w := (happrox w).2
  have hQz_le_Qw : squared Q 0 z ≤ squared Q 0 w := hQmin w hw_ne
  have hεw : ε * (squared B 0 w + δ₀) < δ₀ := by
    calc ε * (squared B 0 w + δ₀)
        ≤ ε * (squared B 0 z₀ + δ₀) :=
          mul_le_mul_of_nonneg_left (by linarith) hε0
      _ < δ₀ := hε_small
  have hexpand : (1 - ε) * (squared B 0 w + δ₀) =
      squared B 0 w + δ₀ - ε * (squared B 0 w + δ₀) := by ring
  linarith


variable {m n : ℕ}
def tolerance (B : Spec.Basis m n) (z₀ : Spec.Coeff n) : ℚ :=
  1 / ((key B 0 z₀).natAbs + 2 : ℚ)

theorem tolerance_pos (B : Spec.Basis m n) (z₀ : Spec.Coeff n) : 0 < tolerance B z₀ := by
  unfold tolerance
  positivity

theorem sufficient (B : Spec.Basis m n) (z₀ : Spec.Coeff n) :
    tolerance B z₀ * (squared B 0 z₀ + 1 / ((denominator B 0 : ℚ) ^ 2)) <
      1 / ((denominator B 0 : ℚ) ^ 2) := by
  have hd := denominator_pos B 0
  have h : (key B 0 z₀ : ℚ) ≤ ((key B 0 z₀).natAbs : ℚ) := by
    simpa only [Int.cast_natCast] using (Int.cast_le (R := ℚ)).mpr (Int.le_natAbs : key B 0 z₀ ≤ ((key B 0 z₀).natAbs : ℤ))
  rw [key_eq] at h
  unfold tolerance
  rw [one_div, inv_mul_lt_iff₀ (by positivity), ← mul_div_assoc]
  have hpos : 0 < (denominator B 0 : ℚ)^2 := by positivity
  field_simp
  nlinarith

theorem preserve (B : Spec.Basis m n) (Q : Spec.Basis n n) (z₀ : Spec.Coeff n)
    (hn : z₀ ≠ 0) (dist : ∀ y, (1-tolerance B z₀)*squared B 0 y ≤ squared Q 0 y ∧
      squared Q 0 y ≤ squared B 0 y) :
    ∀ z, Spec.Shortest Q z → Spec.Shortest B z :=
  exact_svp_perturbation_sound B Q z₀ hn _ (tolerance_pos B z₀).le (sufficient B z₀) dist

end CVPRelease.SquareBridge
