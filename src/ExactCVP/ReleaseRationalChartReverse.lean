import ExactCVP.ReleaseRationalChartGeometry
import ExactCVP.ReleaseReverse

/-!
# From rational parameters to the actual reverse draw

Only the proofs use real square roots. The reader receives a rational square,
a target, and a lift, and computes its own width bit budget. Agreement with
the GPV coordinate law holds for any compatible realization, without a lower
bound on the width beyond positivity. The chart law uses its usual bounds.
-/

namespace CVPRelease.RationalChart

open CVP.FixedMoves (Ambient)
open CVP.FlagBasis CVP.RankGap CVPBase GDD.Sampling
open scoped InnerProductSpace

variable {m n d n₀ : ℕ} (C : Matrix (Fin m) (Fin n) ℚ) (hd : d ≤ n)

/-- One uniform reservation for every possible history and lift at this cut. -/
def widthBits (Q : ℚ) : ℕ :=
  Grid.maxOf fun i => ScalarBounds.ratBits (widthSq C hd Q i)

theorem le_widthBits (Q : ℚ) (i : Fin d) :
    ScalarBounds.ratBits (widthSq C hd Q i) ≤ widthBits C hd Q :=
  Grid.le_maxOf (fun j => ScalarBounds.ratBits (widthSq C hd Q j)) i

/-- The executable reverse sampler. The tape length is determined by the rational data. -/
def reader (Q : ℚ) (target u : Fin m → ℚ) (precision : ℕ) :
    Scalar.Tape (Reverse.tapeBits d (widthBits C hd Q) precision) → (Fin d → ℤ) :=
  Reverse.program (widthBits C hd Q) precision (widthSq C hd Q) (center C hd target u)

theorem center_before (target u : Fin m → ℚ) (i : Fin d) (z : Fin d → ℤ) :
    center C hd target u i (Reverse.before i z) = center C hd target u i z :=
  center_congr C hd target u i fun _ h => ite_eq_left h

theorem idealKernel_readsSuffix (target u : Fin m → ℚ) {Q : ℚ}
    (hq : ∀ i, 0 < widthSq C hd Q i) :
    ReadsSuffix (Reverse.idealKernel (widthSq C hd Q) (center C hd target u) hq) := by
  intro i z w h
  rw [Reverse.idealKernel, Reverse.idealKernel, center_congr C hd target u i h]

theorem reader_tv (target u : Fin m → ℚ) {Q : ℚ} (hq : ∀ i, 0 < widthSq C hd Q i)
    {precision : ℕ} (hp : 1 ≤ precision) :
    GDD.Prob.tvDist
      ((Draw.uniform _).map (reader C hd Q target u precision))
      (reversePMF 0 d (Reverse.idealKernel (widthSq C hd Q) (center C hd target u) hq)) ≤
      (d : ℝ) / 2 ^ precision :=
  Reverse.program_tv hq (le_widthBits C hd Q) hp _

section Chart

variable {K P : AddSubgroup (Ambient m)} {S : Submodule ℝ (Ambient m)}
    (a : Chart.Data K P S d)
    (hv : ∀ i, GPVChart.prefixVector a i = column (columnMap C) (i.castLE hd))
    (target u : Fin m → ℚ) (p : P)
    (hu : (a.representative p : Ambient m) = euclideanEmbedding u)
    {s : ℝ} {Q : ℚ} (hs : s ^ 2 = (Q : ℝ))

include hv hu hs

/-- Pointwise identity at every integer history, with the correct positive branch
of the square root supplied by positivity of the geometric width. -/
theorem idealKernel_eq (hq : ∀ i, 0 < widthSq C hd Q i) (i : Fin d)
    (hw : 0 < GPVChart.prefixWidth a s i) (z : Fin d → ℤ) :
    Reverse.idealKernel (widthSq C hd Q) (center C hd target u) hq i z =
      scalarPMF hw (GPVChart.prefixCenter a (euclideanEmbedding target) p i z) := by
  apply PMF.ext
  intro j
  rw [Reverse.idealKernel, scalarPMF_apply, scalarPMF_apply, prefixCenter_eq C hd a hv _ u p hu,
    ← prefixWidth_sq C hd a hv hs, Real.sqrt_sq hw.le]

/-- The rational reverse kernel agrees with the GPV coordinates in every
compatible real frame. No frame or matrix of real basis coordinates enters the reader. -/
theorem gpvCoordinates_eq_reverse (hq : ∀ i, 0 < widthSq C hd Q i)
    (I : S ≃ₗᵢ[ℝ] GDD.Lattice.E d) (B : GDD.Lattice.Basis d)
    (h : GPVChart.Compatible a I B) (hs₀ : 0 < s) :
    gpvCoordinates B hs₀ (GPVChart.shift a I (euclideanEmbedding target) p) =
      reversePMF 0 d (Reverse.idealKernel (widthSq C hd Q) (center C hd target u) hq) := by
  rw [gpvCoordinates_eq]
  apply congrArg (reversePMF 0 d)
  funext i z
  have hw : 0 < GPVChart.prefixWidth a s i := by
    rw [GPVChart.prefixWidth, ← GPVChart.gsWidth_ambient a I B h]
    exact gsWidth_pos B hs₀ i
  rw [idealKernel_eq C hd a hv target u p hu hs hq i hw]
  apply PMF.ext
  intro j
  rw [scalarPMF_apply, scalarPMF_apply, GPVChart.gsCenter_ambient a I B h,
    GPVChart.gsWidth_ambient a I B h, GPVChart.prefixWidth]

variable (hspan : Submodule.span ℝ (slice K S : Set (Ambient m)) = S)
    (hfin : Module.finrank ℝ S = d)
    (hn : 4 ≤ n₀) (hsize : d ≤ n₀) (hwide : GPVChart.prefixMax a * (n₀ : ℝ) ^ 2 ≤ s)

/-- Exact equality with the draw of the chart law, including the empty reverse scan. -/
theorem chartLaw_draw_eq (hq : ∀ i, 0 < widthSq C hd Q i) :
    (GPVChart.chartLaw a hspan hfin (euclideanEmbedding target) hn hsize hwide).draw p =
      reversePMF 0 d (Reverse.idealKernel (widthSq C hd Q) (center C hd target u) hq) := by
  rw [GPVChart.chartLaw_draw]
  apply congrArg (reversePMF 0 d)
  funext i z
  exact (idealKernel_eq C hd a hv target u p hu hs hq i
    (GPVChart.prefixWidth_pos a hspan hfin hn hwide i) z).symm

/-- Bounds for the implemented conditional draw with no supplied bit budget
or independent assumptions on the rational denominators. -/
theorem reader_tv_chartLaw {precision : ℕ} (hp : 1 ≤ precision) :
    GDD.Prob.tvDist
      ((Draw.uniform _).map (reader C hd Q target u precision))
      ((GPVChart.chartLaw a hspan hfin (euclideanEmbedding target) hn hsize hwide).draw p) ≤
      (d : ℝ) / 2 ^ precision := by
  have hq (i : Fin d) : 0 < widthSq C hd Q i := by
    apply (Rat.cast_pos (K := ℝ)).mp
    rw [← prefixWidth_sq C hd a hv hs]
    exact sq_pos_of_pos (GPVChart.prefixWidth_pos a hspan hfin hn hwide i)
  rw [chartLaw_draw_eq C hd a hv target u p hu hs hspan hfin hn hsize hwide hq]
  exact reader_tv C hd target u hq hp

end Chart

#print axioms widthBits
#print axioms reader
#print axioms le_widthBits
#print axioms center_before
#print axioms idealKernel_readsSuffix
#print axioms reader_tv
#print axioms idealKernel_eq
#print axioms gpvCoordinates_eq_reverse
#print axioms chartLaw_draw_eq
#print axioms reader_tv_chartLaw

end CVPRelease.RationalChart
