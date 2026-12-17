import ExactCVP.ReleaseAffineGrowth
import ExactCVP.ReleaseSpineBits
import ExactCVP.ReleaseShortBits

/-!
# Magnitude growth for a finite reverse draw

The width of the tape reservation and the bound on the rational fields can
differ. Only the latter enters the growth estimate. The suffix contributes
a single initial factor of `2 ^ Y` to the bound of `AffineGrowth.output`.
-/

namespace CVPRelease.CenterBits

open CVP.BinaryFiber CVPBase GDD.Sampling RationalChart
open ScalarBounds (ratBits)

variable {m n k H Y p w : ℕ}

/-- Input bounds for a cut. Only the prefix rows and their strictly later
columns are read. No condition is imposed on the center function. -/
structure Fields (C : Spec.Basis m n) (hk : k ≤ n) (t : Fin m → ℚ)
    (q : Fin k → ℚ) (H : ℕ) : Prop where
  coordinate : ∀ i : Fin k, Spine.Fits H (gsCoordinate C (i.castLE hk) t)
  coefficient : ∀ i : Fin k, ∀ j, i.castLE hk < j → Spine.Fits H (gsCoeff C (i.castLE hk) j)
  positive : ∀ i, 0 < q i
  width : ∀ i, Spine.Fits H (q i)

theorem fits_iff {a : ℚ} : Spine.Fits H a ↔ ratBits a ≤ H :=
  ScalarBounds.ratBits_le_iff_lt.symm

theorem Fields.reservation {C : Spec.Basis m n} {hk : k ≤ n} {t : Fin m → ℚ}
    {q : Fin k → ℚ} (h : Fields C hk t q H) (i : Fin k) : ratBits (q i) ≤ H :=
  fits_iff.mp (h.width i)

/-- Per-level increment, uniform in the cut and the ambient row count. -/
def outputGrowth (n H p : ℕ) : ℕ := n * (n + H + p + 4) + 1

theorem fits_abs {a : ℚ} (ha : Spine.Fits H a) : |a| ≤ 2 ^ H :=
  (ShortBits.rat_abs_le a).trans (pow_le_pow_right₀ (by norm_num) ha.size.1)

/-- Exact window parameters, their geometric interpretation, and a dyadic
radius bound. The last estimate uses the binary shift of the rounded width. -/
theorem scalar_window {q : ℚ} (hq : 0 < q) (hw : Spine.Fits H q) (hp : 1 ≤ p) :
    let b := scalarCeilWidth q
    let T := scalarBudgetT (1 / 2 ^ p)
    (b : ℝ) ≤ 2 * max 1 (Real.sqrt (q : ℝ)) ∧
      scalarRadius b T = 4 * b * (p + 3) ∧
      (scalarRadius b T : ℚ) ≤ 2 ^ (H + p + 3) := by
  refine ⟨(scalarCeilWidth_bounds hq).2.le, ?_, ?_⟩
  · rw [ScalarBounds.scalarBudgetT_eq, scalarRadius_eq]
  · have hr := ScalarBounds.radius_le_pow hq (fits_iff.mp hw) hp
    have h := hr.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (H + 1) / 2 + p + 3 ≤ H + p + 3 by omega))
    exact_mod_cast h

theorem covered_of_size {y : Fin n → ℤ} (hy : ∀ j, (y j).natAbs.size ≤ Y) :
    AffineGrowth.Covered y (2 ^ Y) := by
  intro j
  rw [← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast (Nat.size_le.mp (hy j)).le

theorem size_of_abs {z : ℤ} (h : |(z : ℚ)| ≤ 2 ^ Y) : z.natAbs.size ≤ Y + 1 := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs] at h
  have hz : z.natAbs ≤ 2 ^ Y := by exact_mod_cast h
  exact (Nat.size_le_size hz).trans_eq Nat.size_pow

private theorem growth_factor (hk : k ≤ n) :
    (2 : ℚ) ^ Y * (((n : ℚ) + 2) * 2 ^ (H + p + 3)) ^ k ≤
      2 ^ (Y + n * (n + H + p + 4)) := by
  have hn : (n : ℚ) + 2 ≤ 2 ^ (n + 1) := by
    have h : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    exact_mod_cast (show n + 2 ≤ 2 ^ (n + 1) from h)
  have hf : ((n : ℚ) + 2) * 2 ^ (H + p + 3) ≤ 2 ^ (n + H + p + 4) := by
    rw [show n + H + p + 4 = n + 1 + (H + p + 3) by omega, pow_add _ (n + 1) (H + p + 3)]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  rw [pow_add _ Y, Nat.mul_comm n (n + H + p + 4), pow_mul]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) hf k).trans
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hk)) (by positivity)

variable {d r : ℕ} {A : Spec.Basis m (15*d+r)} {M : Maps (15*d) r} {J : ℕ}
    {hk : k ≤ 15*d+r} {t : Fin m → ℚ} {y : Fin (15*d+r-k) → ℤ} {q : Fin k → ℚ}

/-- A bound on every emitted integer, for any valid reservation. This includes
the modal fallback on a tape with no successful attempt. -/
theorem output_size_of_reservation (h : Fields (levelMatrix A M J) hk t q H)
    (hy : ∀ j, (y j).natAbs.size ≤ Y) (hp : 1 ≤ p) (hw : ∀ i, ratBits (q i) ≤ w)
    (x : Scalar.Tape (IntegerReverse.tapeBits k w p)) (i : Fin k) :
    (IntegerReverse.program w p q (levelCenter A M J hk t y) x i).natAbs.size ≤
      Y + outputGrowth (15*d+r) H p := by
  have field {a : ℚ} (ha : Spine.Fits H a) : |a| ≤ 2 ^ (H + p + 3) :=
    (fits_abs ha).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hz := AffineGrowth.output A M J hk t y
    (B := 2 ^ (H + p + 3)) (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    (covered_of_size hy) (fun j => field (h.coordinate j))
    (fun j l hjl => field (h.coefficient j l hjl)) q h.positive hw hp
    (fun j => (scalar_window (h.positive j) (h.width j) hp).2.2) x
  rw [outputGrowth, ← Nat.add_assoc]
  exact size_of_abs ((hz i).trans (growth_factor hk))

/-- The field budget itself always suffices for the tape reservation. -/
theorem output_size (h : Fields (levelMatrix A M J) hk t q H)
    (hy : ∀ j, (y j).natAbs.size ≤ Y) (hp : 1 ≤ p)
    (x : Scalar.Tape (IntegerReverse.tapeBits k H p)) (i : Fin k) :
    (IntegerReverse.program H p q (levelCenter A M J hk t y) x i).natAbs.size ≤
      Y + outputGrowth (15*d+r) H p :=
  output_size_of_reservation h hy hp h.reservation x i

#print axioms outputGrowth
#print axioms scalar_window
#print axioms output_size

end CVPRelease.CenterBits
