import ExactCVP.ReleaseLevelBitsPolynomial

/-!
# Computed reservations in the level and shared table readers

The reservation is the maximum on the blank key. We certify the programs
on tapes of precisely that size, then identify the draw inside the table
reader on its actual back segment.
-/

namespace CVPRelease.LevelBits

open CVP.BinaryFiber RationalChart Spine
open Reverse (tapeBits before)
open ScalarBounds (ratBits)

variable {p d m k W V Y s : ℕ} {B : Spec.Basis p (15*d+m)} {t : Fin p → ℚ} {Q : ℚ}
    (hB : LinearIndependent ℚ B.col) (hb : ∀ r j, Fits W (B r j))
    (ht : ∀ r, Fits W (t r)) (hQ : 0 < Q) (hV : Fits V Q)
    (M : Maps (15*d) m) (J : ℕ) (hk : k ≤ 15*d+m)

include hB hb ht hQ hV

section Draw

variable {y : Fin (15*d+m-k) → ℤ} (hy : ∀ j, (y j).natAbs.size ≤ Y) (hs : 1 ≤ s)
include hy hs

/-- Both reverse implementations at the computed reservation. Each
certificate is about that implementation's own output and history. -/
theorem computed_bounds :
    let h := H p (15*d+m) W V J
    let w := RationalReader.width B hk J Q
    let q := levelWidthSq B M J hk Q
    let c := levelCenter B M J hk t y
    w ≤ h ∧ ∀ x : Scalar.Tape (tapeBits k w s),
      DrawBounds M J q c y (IntegerReverse.program w s q c x) h Y s ∧
      DrawBounds M J q c y (Reverse.program w s q c x) h Y s := by
  have hf := fields hB hb ht hQ hV M J hk
  exact ⟨width_le hB hb hV J hk, fun x => ⟨integer_of_fields hf hy hs x,
    reverse_of_fields hf hy hs (RationalReader.enough B hk M J Q) x⟩⟩

/-- The chart's own executable prefix and reconstructed coefficients.
Its tape type uses the per-key scan, equal to the shared reservation. -/
theorem levelReader_bounds :
    let h := H p (15*d+m) W V J
    let w := widthBits (levelMatrix B M J) hk Q
    let q := levelWidthSq B M J hk Q
    let c := levelCenter B M J hk t y
    w = RationalReader.width B hk J Q ∧ w ≤ h ∧
      ∀ x : Scalar.Tape (tapeBits k w s),
        DrawBounds M J q c y (levelReader B M J hk Q t y s x) h Y s ∧
        ∀ j, (levelCoeffs B M J hk Q t y s x j).natAbs.size ≤
          Y + liftGrowth (15*d+m) h J s := by
  have hf := fields hB hb ht hQ hV M J hk
  refine ⟨(width_eq ..).symm, CenterBits.widthBits_le hf.width, fun x => ?_⟩
  have bound := reverse_of_fields hf hy hs (le_widthBits _ hk Q) x
  exact ⟨bound, bound.lifted⟩

/-- Direct additive polynomial for the emitted integer, the reduced
center and the reconstructed row, for each tape of the shared size. -/
theorem pointwise :
    let w := RationalReader.width B hk J Q
    let q := levelWidthSq B M J hk Q
    let c := levelCenter B M J hk t y
    let U := Y + growth p (15*d+m) W V J s
    let bounded := fun z : Reverse.State k =>
      (∀ i, (z i).natAbs.size ≤ U) ∧
      (∀ i, ratBits (c i (before i z)) ≤ U) ∧
      ∀ j, (Shear.applyT M J (ChartBasis.concat (15*d+m) z y) j).natAbs.size ≤ U
    ∀ x : Scalar.Tape (tapeBits k w s),
      bounded (IntegerReverse.program w s q c x) ∧ bounded (Reverse.program w s q c x) := by
  intro w q c U bounded x
  have h := (computed_bounds hB hb ht hQ hV M J hk hy hs).2 x
  exact ⟨h.1.polynomial, h.2.polynomial⟩

end Draw

/-- Pointwise statement on the full shared tape, at precision `n₀^3`.
The front segment selects an actual row (possibly the fallback).
Only the size of that row is required. The back segment is the precise
reverse tape used by `Supply.Input.reader`. -/
theorem reader_bounds {N n₀ : ℕ} (rows : Fin N → Fin (15*d+m-k) → ℤ) (fallback : Fin N)
    (hn : 1 ≤ n₀) (a : ℕ) :
    let I := RationalReader.input B hk t rows fallback J Q
    let w := RationalReader.width B hk J Q
    let s := Nat.pow n₀ 3
    let tab := I.table n₀ a
    let u := Suffix.tapeBits tab (s + 2)
    let v := tapeBits k w s
    ∀ x : Front.Bits (I.bits n₀ a w),
      let r := Suffix.drawIndex tab fallback (r := s + 2) (Scalar.front u v x)
      let y := rows r
      let q := levelWidthSq B M J hk Q
      let c := levelCenter B M J hk t y
      let z := Reverse.program w s q c (Scalar.back u v x)
      let out := I.reader n₀ a w J M x
      (∀ j, (y j).natAbs.size ≤ Y) →
        out = Shear.applyT M J (ChartBasis.concat (15*d+m) z y) ∧
        DrawBounds M J q c y z (H p (15*d+m) W V J) Y s ∧
        ∀ j, (out j).natAbs.size ≤ Y + growth p (15*d+m) W V J s := by
  intro I w s tab u v x r y q c z out hy
  have hs : 1 ≤ s := Nat.pow_pos hn
  have bound := ((computed_bounds hB hb ht hQ hV M J hk hy hs).2 (Scalar.back u v x)).2
  exact ⟨rfl, bound, bound.polynomial.2.2⟩

end CVPRelease.LevelBits
