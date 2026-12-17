import ExactCVP.ReleaseTwiceGeometry

/-!
# Exact scaling of the three rows and of their joint score

The coordinate lemmas identify the actual integer rows with the geometric
ones. An integer calculation also identifies their sum with twice the
ordinary cleared residual and their score with four times the original key.
-/

namespace CVPRelease.Twice

open Spec CVPBase.Distance CVP.FixedMoves

variable {m n : ℕ} (B : Basis m n) {t t₁ t₂ : Fin m → ℚ} (h : Coeff n)

theorem clear_real {d : ℕ} (q : ℚ) (hd : q.den ∣ d) :
    (clear d q : ℝ) = (d : ℝ) * (q : ℝ) := by
  simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using
    congrArg (fun x : ℚ => (x : ℝ)) (clear_eq q hd)

theorem image_real (x : Coeff n) (i : Fin m) :
    ((prepare B t t₁ t₂).image x i : ℝ) = (denominator B t : ℝ) * point B x i := by
  rw [Cleared.image_eq]
  simp only [prepare, inputDen_eq, Int.cast_sum, Int.cast_mul, point, Matrix.mulVec,
    dotProduct, PiLp.toLp_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [clear_real _ (entry_dvd B t i j), mul_assoc]

theorem W'_real (p : Placement t t₁ t₂) (a a' : Coeff n) (i : Fin m) :
    ((prepare B t t₁ t₂).W' h a a' i : ℝ) =
      (2 * (denominator B t : ℝ)) * W B t₁ h a a' i := by
  rw [Cleared.W', Int.cast_sub, image_real, W_eq, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.toLp_apply, Int.cast_mul, Int.cast_ofNat]
  change (denominator B t : ℝ) * point B (a + a' + h) i -
    2 * (clear (inputDen B t) (t₁ i) : ℝ) = _
  rw [inputDen_eq, clear_real _ (p.divides B i).1]
  ring

theorem Z'_real (c c' : Coeff n) (i : Fin m) :
    ((prepare B t t₁ t₂).Z' c c' i : ℝ) =
      (2 * (denominator B t : ℝ)) * Z B t₁ h c c' i := by
  rw [Cleared.Z', image_real, Z_eq, PiLp.smul_apply, smul_eq_mul]
  change (denominator B t : ℝ) * point B (c - c') i = _
  ring

theorem V'_real (p : Placement t t₁ t₂) (b : Coeff n) (i : Fin m) :
    ((prepare B t t₁ t₂).V' h b i : ℝ) =
      (2 * (denominator B t : ℝ)) * V B t₂ h b i := by
  have twice : (fun j => 2 * b j + h j) = b + b + h := by
    funext j
    rw [two_mul]
    rfl
  rw [Cleared.V', twice, Int.cast_sub, image_real, V_eq, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.toLp_apply, Int.cast_mul, Int.cast_ofNat]
  change _ - 2 * (clear (inputDen B t) (t₂ i) : ℝ) = _
  rw [inputDen_eq, clear_real _ (p.divides B i).2]
  ring

variable {a a' c c' : Coeff n}

/-- Pointwise integer identity before taking any squares. -/
theorem row_sum (p : Placement t t₁ t₂) (e : label a a' = label c c') (b : Coeff n)
    (i : Fin m) :
    let C := prepare B t t₁ t₂
    C.W' h a a' i + C.Z' c c' i + C.V' h b i =
      2 * ((∑ j, clear (denominator B t) (B i j) * recover h a a' c c' b j) -
        clear (denominator B t) (t i)) := by
  intro C
  have targets : C.first i + C.second i = clear (denominator B t) (t i) := by
    simp only [C, prepare, inputDen_eq]
    rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [clear]
  have total :
      C.image (fun j => a j + a' j + h j) i + C.image (fun j => c j - c' j) i +
        C.image (fun j => 2 * b j + h j) i =
      2 * ∑ j, clear (denominator B t) (B i j) * recover h a a' c c' b j := by
    simp only [Cleared.image_eq, C, prepare, inputDen_eq, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_add, ← mul_add, ← twice_recover e]
    ring
  unfold Cleared.W' Cleared.Z' Cleared.V'
  rw [mul_sub, ← total, ← targets]
  ring

/-- The exact integer score used by the split minimizer. -/
theorem score_key (p : Placement t t₁ t₂) (e : label a a' = label c c') (b : Coeff n) :
    let C := prepare B t t₁ t₂
    (∑ i, (C.W' h a a' i + C.Z' c c' i + C.V' h b i) ^ 2) =
      4 * key B t (recover h a a' c c' b) := by
  intro C
  unfold key
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [row_sum B h p e]
  ring

/-- All cross-triples are scored at the same positive square scale. -/
theorem score_squared (p : Placement t t₁ t₂) (e : label a a' = label c c') (b : Coeff n) :
    let C := prepare B t t₁ t₂
    ((∑ i, (C.W' h a a' i + C.Z' c c' i + C.V' h b i) ^ 2 : ℤ) : ℚ) =
      (2 * (denominator B t : ℚ)) ^ 2 * squared B t (recover h a a' c c' b) := by
  intro C
  rw [score_key B h p e, Int.cast_mul, Int.cast_ofNat, key_eq]
  ring

#print axioms image_real
#print axioms W'_real
#print axioms Z'_real
#print axioms V'_real
#print axioms row_sum
#print axioms score_key
#print axioms score_squared

end CVPRelease.Twice
