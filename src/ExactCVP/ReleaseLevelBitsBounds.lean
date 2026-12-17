import ExactCVP.ReleaseLevelBitsReader

/-!
# A standalone certificate for one level

`level_bounds` takes only the original magnitude estimates, rank and
positivity. `from_input` obtains all three magnitude estimates by scanning
the given data. In both versions the tape is indexed by the reader's
computed width.
-/

namespace CVPRelease.LevelBits

open CVP.BinaryFiber CVPBase RationalChart Spine
open ScalarBounds (ratBits)
open CenterBits (centerGrowth)
open Reverse (State tapeBits)

variable {p n d m k W V Y s : ℕ}

/-- All fields, the common reservation, the reachable windows of both
readers and the pointwise guarantees at that reservation. -/
structure Bounds (B : Spec.Basis p (15*d+m)) (M : Maps (15*d) m) (J : ℕ)
    (hk : k ≤ 15*d+m) (t : Fin p → ℚ) (Q : ℚ) (y : Fin (15*d+m-k) → ℤ)
    (W V Y s : ℕ) : Prop where
  coordinate : ∀ i, Fits (H p (15*d+m) W V J) (gsCoordinate (levelMatrix B M J) i t)
  coefficient : ∀ i j, Fits (H p (15*d+m) W V J) (gsCoeff (levelMatrix B M J) i j)
  fields : CenterBits.Fields (levelMatrix B M J) hk t (levelWidthSq B M J hk Q)
    (H p (15*d+m) W V J)
  reservation : ∀ i, ratBits (levelWidthSq B M J hk Q i) ≤ RationalReader.width B hk J Q
  width : RationalReader.width B hk J Q ≤ H p (15*d+m) W V J
  tape : tapeBits k (RationalReader.width B hk J Q) s ≤ tapeBudget p (15*d+m) W V J s
  denominator : ∀ i v, (levelCenter B M J hk t y i v).den.size ≤ (15*d+m+1) * H p (15*d+m) W V J
  centerWidth : IntegerReverse.CenterWidth s (levelWidthSq B M J hk Q) (levelCenter B M J hk t y)
    (Y + centerGrowth (15*d+m) (H p (15*d+m) W V J) s)
  integerWindow :
    let q := levelWidthSq B M J hk Q
    let c := levelCenter B M J hk t y
    let U := Y + centerGrowth (15*d+m) (H p (15*d+m) W V J) s
    ∀ i v, IntegerReverse.Reachable s q c i v → IntegerReverse.WindowBounds (q i) (c i v) U s
  reverseWindow :
    let q := levelWidthSq B M J hk Q
    let c := levelCenter B M J hk t y
    let U := Y + centerGrowth (15*d+m) (H p (15*d+m) W V J) s
    ∀ i v, Reverse.Reachable s q c i v →
      ratBits (c i v) ≤ U ∧ IntegerReverse.WindowBounds (q i) (c i v) U s
  draw :
    let h := H p (15*d+m) W V J
    let w := RationalReader.width B hk J Q
    let q := levelWidthSq B M J hk Q
    let c := levelCenter B M J hk t y
    ∀ x : Scalar.Tape (tapeBits k w s),
      DrawBounds M J q c y (IntegerReverse.program w s q c x) h Y s ∧
      DrawBounds M J q c y (Reverse.program w s q c x) h Y s

variable {B : Spec.Basis p (15*d+m)} {t : Fin p → ℚ} {Q : ℚ}
    {y : Fin (15*d+m-k) → ℤ}

/-- Main theorem for bounded inputs. The two reachable-state statements
use their respective kernels. The actual draws both use the scan on the
blank key, with no equality assumption between its result and `H`. -/
theorem level_bounds (hB : LinearIndependent ℚ B.col) (hb : ∀ r j, Fits W (B r j))
    (ht : ∀ r, Fits W (t r)) (hQ : 0 < Q) (hV : Fits V Q)
    (M : Maps (15*d) m) (J : ℕ) (hk : k ≤ 15*d+m)
    (hy : ∀ j, (y j).natAbs.size ≤ Y) (hs : 1 ≤ s) :
    Bounds B M J hk t Q y W V Y s := by
  obtain ⟨ha, hc, hpos, hw⟩ := uniform hB hb ht hQ hV M J hk
  obtain ⟨hu, hd, hwin, _⟩ := CenterBits.level_bounds ha hc hpos hw hy hs
  have hres := RationalReader.enough B hk M J Q
  obtain ⟨hwidth, hdraw⟩ := computed_bounds hB hb ht hQ hV M J hk hy hs
  refine ⟨ha, hc, CenterBits.Fields.of_all hk ha hc hpos hw, hres, hwidth,
    tape_le hB hb hV J hk s, hd, hu, hwin, ?_, hdraw⟩
  intro q c U i v hv
  obtain ⟨x, rfl⟩ := (Reverse.reachable_iff hpos hres hs c i v).mp hv
  exact ⟨(hdraw x).2.center i, (hdraw x).2.window i⟩

/-- Exact maximum input magnitude width, including the target even when
there are no columns. -/
def inputWidth (A : Spec.Basis p n) (t : Fin p → ℚ) : ℕ :=
  RationalReader.maximum fun r =>
    max (ratBits (t r)) (RationalReader.maximum fun j => ratBits (A r j))

/-- Exact maximum magnitude width of the old signed integer suffix. -/
def suffixWidth (v : Fin n → ℤ) : ℕ :=
  RationalReader.maximum fun j => ScalarBounds.bits (v j).natAbs

theorem maximum_le_iff {f : Fin n → ℕ} {b : ℕ} :
    RationalReader.maximum f ≤ b ↔ ∀ i, f i ≤ b :=
  ⟨fun h i => (RationalReader.le_maximum f i).trans h, maximum_le⟩

theorem inputWidth_le_iff {A : Spec.Basis p n} :
    inputWidth A t ≤ W ↔ (∀ r j, Fits W (A r j)) ∧ ∀ r, Fits W (t r) := by
  simp only [inputWidth, maximum_le_iff, max_le_iff, CenterBits.fits_iff]
  exact ⟨fun h => ⟨fun r => (h r).2, fun r => (h r).1⟩, fun h r => ⟨h.2 r, h.1 r⟩⟩

theorem suffixWidth_le_iff {v : Fin n → ℤ} :
    suffixWidth v ≤ Y ↔ ∀ j, (v j).natAbs.size ≤ Y := by
  simp only [suffixWidth, maximum_le_iff, ScalarBounds.bits_eq_size]

/-- No supplied width at all. The three scans depend respectively on
the matrix and target, the variance, and the given suffix. -/
theorem from_input (hB : LinearIndependent ℚ B.col) (hQ : 0 < Q)
    (M : Maps (15*d) m) (J : ℕ) (hk : k ≤ 15*d+m)
    (t : Fin p → ℚ) (y : Fin (15*d+m-k) → ℤ) (hs : 1 ≤ s) :
    Bounds B M J hk t Q y (inputWidth B t) (ratBits Q) (suffixWidth y) s := by
  obtain ⟨hb, ht⟩ := (inputWidth_le_iff (A := B) (t := t)).mp le_rfl
  exact level_bounds hB hb ht hQ (CenterBits.fits_iff.mpr le_rfl) M J hk
    (suffixWidth_le_iff.mp le_rfl) hs

end CVPRelease.LevelBits
