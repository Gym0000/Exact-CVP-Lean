import ExactCVP.ReleaseForestBound
import ExactCVP.ReleaseHeadRate
import ExactCVP.ReleaseLayerOriginal
import ExactCVP.ReleaseAuxFinish
import ExactCVP.ReleaseRecursiveWidth
import ExactCVP.ReleaseFuelRate
import ExactCVP.ReleaseLinkRate

/-!
# Magnitude growth of one actual mark

The rank of the matrix and the original precision parameter are independent.
The two parts of a mark's tape are used in order. The categorical part chooses
an index of the actual child list. For the integer reverse draw we pay once for
the suffix, even when the shear mixes the two blocks.
-/

namespace CVPRelease.RootDigits

open CVP CVP.Parameters CVP.IntegerAveraging CVP.BinaryFiber
open Spec (Basis Coeff)
open LinftySVP.Algorithm (bits)

variable {m l n d r k W V Y J i : ℕ} {t : Fin m → ℚ} {Q : ℚ}

/-- A magnitude budget for each occurrence. An extra bit represents the sign. -/
def Rows (Y : ℕ) (xs : List (Coeff l)) : Prop :=
  ∀ y ∈ xs, ∀ j, (y j).natAbs.size ≤ Y

variable {xs : List (Coeff l)}

theorem rows_iff : Rows Y xs ↔ FinishRate.rowWidth xs ≤ Y :=
  FinishRate.rowWidth_le.symm

theorem Rows.mono (h : Rows Y xs) (le : Y ≤ W) : Rows W xs :=
  fun y hy j => (h y hy j).trans le

theorem Rows.strict (h : Rows Y xs) : ∀ y ∈ xs, ForestBound.Fits Y y :=
  fun y hy => ForestBound.fits_iff_size.mpr (h y hy)

theorem Rows.signed (h : Rows Y xs) : ∀ y ∈ xs, ∀ j, bits (y j) + 1 ≤ Y + 1 :=
  fun y hy j => Nat.add_le_add_right (h y hy j) 1

/-- Each component of the rational window uses at most the original width
plus the number of levels. This applies even to an unselected index. -/
theorem window (hV : Spine.Fits V Q) (n i : ℕ) :
    Spine.Fits (V + 24 * ell n * i) (Pick.qSq Q n i) := by
  apply hV.rescale
  · rw [Nat.pow_eq, Pick.N_eq, ← pow_mul]
    exact le_of_eq (congrArg (fun u => (2 : ℕ) ^ u) (by ring))
  · exact Nat.pow_pos (by decide : 0 < 2)

/-- Depth of the actual minimizer. There is no rank comparison in this fact. -/
theorem levels (A : Basis m l) (Q : ℚ) (hn : 0 < n) :
    24 * Regime.logarithm n * (Projector.step A Q n).index - 1 + 1 =
      24 * ell n * (Projector.step A Q n).index :=
  RecPlan.order n hn (Pick.choose_min (Projector.squares A) Q hn).1

/-- The added width for a level of depth J including its root digit.
W covers the rational basis and target and V covers the original variance. -/
def increment (m l n W V J : ℕ) : ℕ :=
  LevelBits.growth m l W (V + J) J (Nat.pow n 3)

section Reader

variable {A : Basis m (15*d+r)}

/-- Exactly the front index chosen by the integer table, with fallback.
The bound is needed only on the selected row. The center and the restored
coefficients use the same additive allowance. -/
theorem selected {N : ℕ} (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hn : 0 < n)
    (hk : k ≤ 15*d+r) (rows : Fin N → Coeff (15*d+r-k)) (fallback : Fin N)
    (a J : ℕ) (M : Maps (15*d) r) :
    let I := RationalReader.input A hk t rows fallback J Q
    let w := RationalReader.width A hk J Q
    let s := Nat.pow n 3
    let tab := IntegerTable.build I.score I.nonempty I.variance (a+s+3)
    let front := Suffix.tapeBits tab (s+2)
    let back := IntegerReverse.tapeBits k w s
    let reader := SeriesReader.reader I n a w J
    ∀ x : Front.Bits reader.count,
      let idx := Suffix.drawIndex tab fallback (r := s+2) (Scalar.front front back x)
      let y := rows idx
      let q := RationalChart.levelWidthSq A M J hk Q
      let c := RationalChart.levelCenter A M J hk t y
      let z := IntegerReverse.program w s q c (Scalar.back front back x)
      let U := Y + LevelBits.growth m (15*d+r) W V J s
      (∀ j, (y j).natAbs.size ≤ Y) →
        reader.read M x = Shear.applyT M J (ChartBasis.concat (15*d+r) z y) ∧
        (∀ j, (z j).natAbs.size ≤ U) ∧
        (∀ j, ScalarBounds.ratBits (c j (Reverse.before j z)) ≤ U) ∧
        ∀ j, (reader.read M x j).natAbs.size ≤ U := by
  intro I w s tab front back reader x idx y q c z U hy
  have hs : 1 ≤ s := Nat.pow_pos hn
  exact ⟨rfl, (LevelBits.pointwise full ha ht pos hv M J hk hy hs
    (Scalar.back front back x)).1⟩

/-- All keys and all seeds of the prepared sampler. The input variance
bound here is on the window, so this works for independent i and J. -/
theorem prepare (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hn : 0 < n) (hv : Spine.Fits V (Pick.qSq Q n i))
    (hk : k ≤ 15*d+r) (J : ℕ) {ys : List (Coeff (15*d+r-k))} (hy : Rows Y ys) :
    let reader := SeriesRows.prepare A hk t Q n i J ys
    ∀ M x j, (reader.read M x j).natAbs.size ≤
      Y + LevelBits.growth m (15*d+r) W V J (Nat.pow n 3) := by
  unfold SeriesRows.prepare
  by_cases ne : 0 < ys.length
  · rw [dite_eq_left ne]
    intro reader M x
    have draw := selected (Y := Y) full ha ht (RecursiveWidth.window_pos pos n i)
      hv hn hk ys.get ⟨0, ne⟩ (ScalarBounds.bits ys.length) J M x
    exact (draw (hy _ (List.get_mem ys _))).2.2.2
  · rw [dite_eq_right ne]
    intro _ _ _ _
    exact Nat.zero_le _

/-- Only the original variance needs a width certificate on the scheduled
reader. In particular the increment contains no weight or row-count term. -/
theorem mark (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hn : 0 < n)
    (hk : k ≤ 15*d+r) (depth : J = 24 * ell n * i)
    {ys : List (Coeff (15*d+r-k))} (hy : Rows Y ys) :
    let reader := SeriesRows.prepare A hk t Q n i J ys
    ∀ M x, ForestBound.Fits (Y + increment m (15*d+r) n W V J) (reader.read M x) := by
  have win : Spine.Fits (V+J) (Pick.qSq Q n i) := by rw [depth]; exact window hv n i
  intro reader M x
  exact ForestBound.fits_iff_size.mpr (prepare full ha ht pos hn win hk J hy M x)

end Reader

#print axioms increment
#print axioms Rows
#print axioms rows_iff
#print axioms Rows.mono
#print axioms Rows.strict
#print axioms Rows.signed
#print axioms levels
#print axioms window
#print axioms selected
#print axioms prepare
#print axioms mark

end CVPRelease.RootDigits
