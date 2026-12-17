import ExactCVP.ReleaseWalkCore

/-! # A uniform initial draw and the average of the adaptive distributions -/

namespace CVPRelease.Walk

open scoped ENNReal

variable {M P : ℕ} {α : Type}

/-- Exactly M equally likely natural numbers, starting at zero. -/
noncomputable def uniform (pos : 0 < M) : PMF (Fin M) :=
  PMF.ofFintype (fun _ => (M : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast pos.ne') (by finiteness))

theorem uniform_apply (pos : 0 < M) (r : Fin M) :
    uniform pos r = (M : ℝ≥0∞)⁻¹ := rfl

theorem uniform_average (pos : 0 < M) (f : Fin M → PMF α) (y : α) :
    ((uniform pos).bind f y).toReal = (∑ r, (f r y).toReal) / (M : ℝ) := by
  rw [PMF.bind_apply, tsum_fintype]
  simp only [uniform_apply, ← Finset.mul_sum]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun i _ => (f i).apply_ne_top _), div_eq_inv_mul]

/-- A list may overcount the exceptional draws. On those draws we use
only nonnegativity of the mass. The conditional loss is charged once. -/
theorem uniform_loss (pos : 0 < M) (f : Fin M → PMF α) (y : α)
    (failures : List ℕ) (count : 16 * failures.length ≤ 5 * M) {d : ℝ} (hd : 0 ≤ d)
    (hit : ∀ r : Fin M, r.val ∉ failures → 1 - d ≤ (f r y).toReal) :
    1 - (5/16 + d) ≤ ((uniform pos).bind f y).toReal := by
  let badDraws := Finset.univ.filter (fun r : Fin M => r.val ∈ failures)
  have inj : badDraws.card ≤ failures.toFinset.card := by
    apply Finset.card_le_card_of_injOn Fin.val
    · intro r hr
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hr).2
    · exact Fin.val_injective.injOn
  have badNat := (Nat.mul_le_mul_left 16 (inj.trans failures.toFinset_card_le)).trans count
  have badReal : 16 * (badDraws.card : ℝ) ≤ 5 * (M : ℝ) := by exact_mod_cast badNat
  have lower : ∑ r : Fin M, ((1 - d) - if r.val ∈ failures then (1 : ℝ) else 0) ≤
      ∑ r : Fin M, (f r y).toReal := by
    refine Finset.sum_le_sum fun r _ => ?_
    split
    · exact le_trans (by linarith : 1 - d - 1 ≤ 0) ENNReal.toReal_nonneg
    · next h => simpa only [sub_zero] using hit r h
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at lower
  change (M : ℝ) * (1 - d) - badDraws.card ≤ _ at lower
  rw [uniform_average, le_div_iff₀ (show 0 < (M : ℝ) by exact_mod_cast pos)]
  linarith only [badReal, lower]

/-- An initial uniform bit string selects one adaptive decision tree.
The bit length and the tree builder are ordinary executable data. -/
structure Experiment (P : ℕ) (α : Type) where
  bits : ℕ
  plan : Fin (Nat.pow 2 bits) → Tree P α

/-- Draw once. All later randomness comes from the supplied kernel. -/
noncomputable def Experiment.eval (e : Experiment P α) (K : Kernel P) : PMF α :=
  (uniform (Nat.two_pow_pos e.bits)).bind fun r => (e.plan r).eval K

theorem Experiment.average (e : Experiment P α) (K : Kernel P) (y : α) :
    (e.eval K y).toReal =
      (∑ r, ((e.plan r).eval K y).toReal) / ((2^e.bits : ℕ) : ℝ) :=
  uniform_average _ (fun r => (e.plan r).eval K) y

end CVPRelease.Walk
