import ExactCVP.ReleaseCenterBits
import ExactCVP.ReleaseProjectionBits
import ExactCVP.ReleaseRowGrowth
import ExactCVP.ReleaseRationalReader
import ExactCVP.ReleaseLevelBitsChain
import ExactCVP.ReleaseLevelBitsBoundary

/-!
# Bit bounds for the binary level from its rational input

Write `n = 15*d+m`. The field polynomial `H p n W V J` is computed as

* `E = n + (n+1)*W + J + 1` for entries of the changed matrix,
* `G = ProjectionBits.poly p n E` for Gram–Schmidt entries and squared lengths,
* `H = (p+1)*(G+E+1) + V + G` for the three types of scalar fields.

`release` uses this one budget simultaneously for all keys and cuts.
`level_bounds` gives named projections, including reachable-state and
coin guarantees. `from_input` computes even the input widths.
`reader_bounds` follows the selected suffix through the actual shared
table reader, and `levelReader_bounds` covers the chart's own reader.

For precision `s`, the common magnitude bound is `Y + growth p n W V J s`.
The old suffix width `Y` occurs once. The reverse induction only propagates
integer magnitudes. A single cleared sum then bounds each rational center.
The tape reservation is the reader's scan on the blank key.

For projected descendants, initialize `ChainInput.start` once and pass
`ChainInput.suffix` through each cut. With uniform caps on the variance
width, level and precision, `ChainInput.step` increases the accumulated
budget by exactly one copy of `chainGrowth`.
-/

namespace CVPRelease.LevelBits

open CVP.BinaryFiber CVPBase RationalChart Spine
open ScalarBounds (ratBits)

/-- Closed form of the field polynomial in the two preliminary budgets. -/
theorem H_eq (p n W V J : ℕ) :
    let E := n + (n + 1) * W + J + 1
    let G := ProjectionBits.poly p n E
    H p n W V J = (p + 1) * (G + E + 1) + V + G := by
  intro E G
  have he : entryBits n W J = E := by unfold entryBits E; ring
  unfold H gsBits dotBits
  rw [he]
  unfold G
  ring

/-- One polynomial for the whole family. There is no cut lower bound
or condition on the position of the target. Both draw certificates
refer to the exact same type of tape, with each program's own output.
Use `DrawBounds.polynomial` for the common bound on that output, the
centers it sees, and the reconstruction in original coordinates. -/
theorem release {p d m W V : ℕ} {B : Spec.Basis p (15*d+m)} {t : Fin p → ℚ} {Q : ℚ}
    (hB : LinearIndependent ℚ B.col) (hb : ∀ r j, Fits W (B r j))
    (ht : ∀ r, Fits W (t r)) (hQ : 0 < Q) (hV : Fits V Q) (J : ℕ) :
    let n := 15*d+m
    let h := H p n W V J
    h ≤ 16 * (p+n+W+V+J+1)^6 ∧
    (∀ s, growth p n W V J s ≤ 64 * (p+n+W+V+J+s+1)^7) ∧
    ∀ {k : ℕ} (hk : k ≤ n),
      let w := RationalReader.width B hk J Q
      w ≤ h ∧ ∀ M : Maps (15*d) m,
        let C := levelMatrix B M J
        let q := levelWidthSq B M J hk Q
        (∀ i, Fits h (gsCoordinate C i t)) ∧
        (∀ i j, Fits h (gsCoeff C i j)) ∧
        (∀ i, 0 < q i ∧ Fits h (q i) ∧ ratBits (q i) ≤ w) ∧
        CenterBits.Fields C hk t q h ∧
        ∀ {s Y : ℕ} (y : Fin (n-k) → ℤ), (∀ j, (y j).natAbs.size ≤ Y) → 1 ≤ s →
          let c := levelCenter B M J hk t y
          let U := Y + CenterBits.centerGrowth n h s
          IntegerReverse.CenterWidth s q c U ∧
          (∀ i v, (c i v).den.size ≤ (n+1)*h) ∧
          ∀ x : Scalar.Tape (Reverse.tapeBits k w s),
            DrawBounds M J q c y (IntegerReverse.program w s q c x) h Y s ∧
            DrawBounds M J q c y (Reverse.program w s q c x) h Y s := by
  intro n h
  refine ⟨H_le_sixth .., growth_le_seventh p n W V J, ?_⟩
  intro k hk w
  refine ⟨width_le hB hb hV J hk, ?_⟩
  intro M C q
  obtain ⟨ha, hc, hp, hw⟩ := uniform hB hb ht hQ hV M J hk
  refine ⟨ha, hc, fun i => ⟨hp i, hw i, RationalReader.enough B hk M J Q i⟩,
    CenterBits.Fields.of_all hk ha hc hp hw, ?_⟩
  intro s Y y hy hs
  have cert := level_bounds hB hb ht hQ hV M J hk hy hs
  exact ⟨cert.centerWidth, cert.denominator, cert.draw⟩

-- Executable budgets, scans and programs.
#print axioms entryBits
#print axioms dotBits
#print axioms gsBits
#print axioms H
#print axioms liftGrowth
#print axioms growth
#print axioms chainGrowth
#print axioms tapeBudget
#print axioms inputWidth
#print axioms suffixWidth
#print axioms levelMatrix
#print axioms levelWidthSq
#print axioms levelCenter
#print axioms widthBits
#print axioms Shear.applyT
#print axioms ChartBasis.concat
#print axioms RationalReader.maximum
#print axioms RationalReader.blanks
#print axioms RationalReader.width
#print axioms RationalReader.input
#print axioms Supply.Input.bits
#print axioms Supply.Input.reader
#print axioms Reverse.tapeBits
#print axioms Reverse.program
#print axioms IntegerReverse.program
#print axioms levelReader
#print axioms levelCoeffs

-- Clearing, field estimates and tape reservations.
#print axioms vector_scale
#print axioms dot_of_cleared
#print axioms dot_fits
#print axioms div_fits
#print axioms le_entryBits
#print axioms levelMatrix_fits
#print axioms coordinate_fits
#print axioms width_fits_of_length
#print axioms uniform
#print axioms fields
#print axioms maximum_le
#print axioms width_eq
#print axioms width_le_length
#print axioms width_le

-- Pointwise bounds and their fixed-degree witnesses.
#print axioms DrawBounds
#print axioms Bounds
#print axioms ChainInput
#print axioms lift_size
#print axioms window_output_size
#print axioms center_of_output
#print axioms reverse_of_fields
#print axioms integer_of_fields
#print axioms H_eq
#print axioms H_mono
#print axioms H_le_sixth
#print axioms growth_eq
#print axioms growth_le_seventh
#print axioms growth_covers
#print axioms DrawBounds.polynomial
#print axioms tape_le
#print axioms computed_bounds
#print axioms levelReader_bounds
#print axioms pointwise
#print axioms reader_bounds
#print axioms maximum_le_iff
#print axioms inputWidth_le_iff
#print axioms suffixWidth_le_iff
#print axioms level_bounds
#print axioms from_input
#print axioms ChainInput.start
#print axioms ChainInput.suffix
#print axioms ChainInput.cast
#print axioms chainGrowth_le
#print axioms growth_mono
#print axioms ChainInput.step
#print axioms release

-- Endpoint cuts, reduced fields, distinct keys and an attained suffix bound.
#print axioms empty_cut
#print axioms full_cut
#print axioms empty_input
#print axioms rectangular_fields
#print axioms strict_reservation
#print axioms binary_shear
#print axioms suffix_attained

end CVPRelease.LevelBits
