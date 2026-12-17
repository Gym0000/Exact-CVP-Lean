module

public import RSA.Spec.Main
import RSA.SpecFacts.Encoding

public section

namespace RSA.SpecFacts

open RSA.Spec

/-- Clear the positive denominator without subtracting natural exponents. -/
theorem smallD_iff_real {ε : ℚ} {N d : ℕ} (hε : 0 < ε) (hN : 1 ≤ N) :
    SmallD ε N d ↔ (d : ℝ) ≤ (N : ℝ) ^ ((11 : ℝ) / 42 - ε) := by
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hden : (ε.den : ℝ) ≠ 0 := by exact_mod_cast ε.den_pos.ne'
  have hnum : (ε.num.toNat : ℝ) = (ε.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hε.le)
  have heq : ((11 : ℝ) / 42 - ε) * ((42 * ε.den : ℕ) : ℝ) =
      ((11 * ε.den : ℕ) : ℝ) - ((42 * ε.num.toNat : ℕ) : ℝ) := by
    push_cast
    rw [hnum, Rat.cast_def]
    field_simp
  have hpow : ((N : ℝ) ^ ((11 : ℝ) / 42 - ε)) ^ (42 * ε.den) =
      (N : ℝ) ^ (11 * ε.den) / (N : ℝ) ^ (42 * ε.num.toNat) := by
    rw [← Real.rpow_mul_natCast hpos.le, heq, Real.rpow_sub hpos,
      Real.rpow_natCast, Real.rpow_natCast]
  have hexp : 42 * ε.den ≠ 0 := Nat.mul_ne_zero (by decide) ε.den_pos.ne'
  rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg d) (Real.rpow_nonneg hpos.le _) hexp,
    hpow, le_div_iff₀ (pow_pos hpos _)]
  unfold SmallD
  exact_mod_cast Iff.rfl

/-- One pair of rational parameters works for the entire family with the given real
parameters. In particular the polynomial constants can still precede the input. -/
theorem rational_parameters_cover_reals {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ a b : ℚ, 0 < a ∧ 0 < b ∧ ∀ N d e : ℕ, 1 ≤ N →
      (d : ℝ) ≤ (N : ℝ) ^ ((11 : ℝ) / 42 - ε) → c * N ≤ e →
      SmallD a N d ∧ b * (N : ℚ) ≤ e := by
  obtain ⟨a, ha, haε⟩ := exists_rat_btwn hε
  obtain ⟨b, hb, hbc⟩ := exists_rat_btwn hc
  have ha' : 0 < a := by exact_mod_cast ha
  refine ⟨a, b, ha', by exact_mod_cast hb, ?_⟩
  intro N d e hN hd he
  constructor
  · exact (smallD_iff_real ha' hN).2 (hd.trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)))
  · exact_mod_cast (mul_le_mul_of_nonneg_right hbc.le (Nat.cast_nonneg N)).trans he

private theorem inverse_properties {p q e : ℕ}
    (hc : e.Coprime (phi p q)) (hφ : 1 < phi p q) :
    1 ≤ privExp p q e ∧ privExp p q e < phi p q ∧
      e * privExp p q e ≡ 1 [MOD phi p q] := by
  classical
  obtain ⟨m, hm, hmres⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hφ
  have hmpos : 0 < m := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hmres
  have hmmod : e * m ≡ 1 [MOD phi p q] := hmres.trans (Nat.mod_eq_of_lt hφ).symm
  have hex : ∃ d, 0 < d ∧ e * d ≡ 1 [MOD phi p q] := ⟨m, hmpos, hmmod⟩
  rw [privExp, dite_eq_left hex]
  exact ⟨(Nat.find_spec hex).1, (Nat.find_min' hex ⟨hmpos, hmmod⟩).trans_lt hm,
    (Nat.find_spec hex).2⟩

private theorem inverse_unique {p q e d : ℕ}
    (hc : e.Coprime (phi p q)) (hφ : 1 < phi p q)
    (hd : d < phi p q) (hmod : e * d ≡ 1 [MOD phi p q]) :
    d = privExp p q e := by
  obtain ⟨_, hlt, hm⟩ := inverse_properties hc hφ
  exact (Nat.ModEq.cancel_left_of_coprime hc.symm (hmod.trans hm.symm)).eq_of_lt_of_lt hd hlt

theorem privExp_correct_unique {ε c : ℚ} {p q e : ℕ} (h : Valid ε c p q e) :
    1 ≤ privExp p q e ∧ privExp p q e < phi p q ∧
    e * privExp p q e ≡ 1 [MOD phi p q] ∧
    ∀ d, 1 ≤ d → d < phi p q → e * d ≡ 1 [MOD phi p q] → d = privExp p q e := by
  obtain ⟨_, _, _, _, h₁, h₂, hc, _, _⟩ := h
  obtain ⟨hpos, hlt, hmod⟩ := inverse_properties hc (h₁.trans h₂)
  exact ⟨hpos, hlt, hmod, fun _ _ hd hm => inverse_unique hc (h₁.trans h₂) hd hm⟩

theorem privExp_le_positive_inverse {p q e d : ℕ} (hd : 0 < d)
    (hm : e * d ≡ 1 [MOD phi p q]) : privExp p q e ≤ d := by
  classical
  have hex : ∃ n, 0 < n ∧ e * n ≡ 1 [MOD phi p q] := ⟨d, hd, hm⟩
  rw [privExp, dite_eq_left hex]
  exact Nat.find_min' hex ⟨hd, hm⟩

end RSA.SpecFacts
