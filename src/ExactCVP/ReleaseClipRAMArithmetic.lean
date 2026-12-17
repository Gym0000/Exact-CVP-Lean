import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseNetBounds
import ExactCVP.ReleaseMatVec
import ExactCVP.ReleaseDenomRAM

/-! # The closed ball test with an arbitrary positive integral scale -/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits bits_mul_bound bits_sub_bound)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

open CVPBase.Distance

variable {m n w u : ℕ} {A : Spec.Basis m n} {X : IntTable m n} {e : ℤ}
  {z : Spec.Coeff n}

/-- The scale may include factors from the original target. -/
structure Scaled (A : Spec.Basis m n) (X : IntTable m n) (e : ℤ) : Prop where
  pos : 0 < e
  entry : ∀ i j, (X i j : ℚ) = (e : ℚ) * A i j

def threshold (e : ℤ) (u : ℕ) : ℤ := (e * 2^u)^2

theorem input_scaled (A : Spec.Basis m n) (t : Fin m → ℚ) :
    Scaled A (Twice.prepare A t t 0).matrix (Twice.inputDen A t : ℤ) := by
  constructor
  · rw [Twice.inputDen_eq]
    exact_mod_cast denominator_pos A t
  · intro i j
    simp only [Twice.prepare, Twice.inputDen_eq, Int.cast_natCast]
    exact clear_eq _ (entry_dvd A t i j)

theorem Scaled.score_eq (h : Scaled A X e) (z : Spec.Coeff n) :
    (ScoreRAM.score X 0 z : ℚ) = (e : ℚ)^2 * squared A 0 z := by
  simp only [ScoreRAM.score, ScoreRAM.square, ScoreRAM.dot, squared,
    Pi.zero_apply, sub_zero, Int.cast_sum, Int.cast_pow, Int.cast_mul, h.entry,
    mul_assoc, ← Finset.mul_sum, mul_pow]

theorem Scaled.le_iff (h : Scaled A X e) (u : ℕ) (z : Spec.Coeff n) :
    ScoreRAM.score X 0 z ≤ threshold e u ↔ Moves.inside A u z = true := by
  have pos : (0 : ℚ) < e := by exact_mod_cast h.pos
  rw [Moves.inside_iff_squared, ← Int.cast_le (R := ℚ), h.score_eq, threshold,
    Int.cast_pow, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_pow,
    mul_le_mul_iff_right₀ (pow_pos pos 2)]

theorem Scaled.clip_eq (h : Scaled A X e) (u : ℕ) (z : Spec.Coeff n) :
    Moves.clip A u z = if ScoreRAM.score X 0 z ≤ threshold e u then z else 0 := by
  simp only [Moves.clip, h.le_iff]
  rfl

theorem fits_zero (m w : ℕ) : Fits w (0 : Fin m → ℤ) := fun _ => Nat.zero_le _

theorem fits_clip (hz : Fits w z) (A : Spec.Basis m n) (u : ℕ) :
    Fits w (Moves.clip A u z) :=
  NetBounds.Words.clip hz A u

theorem radius_bits (u : ℕ) : bits ((2 : ℤ)^u) ≤ u+1 := by
  have h : bits (((2^u : ℕ) : ℤ)) ≤ u+1 := NetBounds.radius_size le_rfl
  simpa using h

theorem scaled_bits (he : bits e ≤ w) (u : ℕ) : bits (e * 2^u) ≤ w + (u+1) :=
  (bits_mul_bound ..).trans (Nat.add_le_add he (radius_bits u))

theorem threshold_bits (he : bits e ≤ w) (u : ℕ) :
    bits (threshold e u) ≤ 2*(w + (u+1)) := by
  rw [threshold, pow_two, two_mul]
  exact (bits_mul_bound ..).trans (Nat.add_le_add (scaled_bits he u) (scaled_bits he u))

/-- Includes the signed subtraction used to branch on strict excess. -/
def width (w m n u : ℕ) := max (ScoreRAM.scoreWidth w m n) (2*(w + (u+1))) + 1

theorem diff_bits (hx : FitsTable w X) (hz : Fits w z) (he : bits e ≤ w) (u : ℕ) :
    bits (ScoreRAM.score X 0 z - threshold e u) ≤ width w m n u :=
  bits_sub_bound _ _ ((ScoreRAM.score_bits hx (fits_zero m w) hz).trans (le_max_left ..))
    ((threshold_bits he u).trans (le_max_right ..))

#print axioms input_scaled
#print axioms Scaled.clip_eq
#print axioms diff_bits
#print axioms Scaled.score_eq
#print axioms Scaled.le_iff
#print axioms fits_clip
#print axioms fits_zero
#print axioms threshold_bits
#print axioms scaled_bits
#print axioms radius_bits

end CVPRelease.ClipRAM
